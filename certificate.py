"""Generate a Lean proof excluding a four-uniform representation of the 4×5 rook graph.

CaDiCaL supplies a RUP derivation. The generated declarations prove each retained
input constraint and propagation step inside Lean, starting from SortedLayout.
"""
import argparse
from itertools import combinations
from pathlib import Path
import subprocess
import tempfile


# Occurrence number = 4*(5*row+column)+copy. A negative literal reverses its order.
PAIRS = list(combinations(range(80), 2))
INDEX = {pair: i for i, pair in enumerate(PAIRS, 1)}


def before(a, b):
    return INDEX[a, b] if a < b else -INDEX[b, a]


def endpoints(literal):
    a, b = PAIRS[abs(literal) - 1]
    return (a, b) if literal > 0 else (b, a)


def constraints():
    """Yield each signed clause with a Lean proof assuming its literals are false."""
    for a, b, c in combinations(range(80), 3):
        x, y, z = before(a, b), before(b, c), before(a, c)
        yield [-x, -y, z], 'w.cycle h0 h1 h2'
        yield [x, y, -z], 'w.cycle h1 h0 h2'
    for x in range(20):
        for j, field in enumerate(['.1', '.2.1', '.2.2']):
            a = 4*x + j
            yield [before(a, a+1)], f'Nat.lt_asymm (w.ordered {x} (by decide)){field} h0'
    for a, b in combinations(range(20), 2):
        adjacent = a//5 == b//5 or a%5 == b%5
        for x, y in [(a, b), (b, a)]:
            sequence = [4*v + j for j in range(4) for v in (x, y)]
            chain = [before(s, t) for s, t in zip(sequence, sequence[1:])]
            args = f'{x} {y} (by decide) (by decide) (by decide) (by decide)'
            if adjacent:
                for j, literal in enumerate(chain[1:], 1):
                    field = '.2'*j + ('.1' if j < 6 else '')
                    yield [-chain[0], literal], f'Nat.lt_asymm (w.edgeChain {args} h0){field} h1'
            else:
                yield [-lit for lit in chain], f'w.nonedge {args} ⟨h0,h1,h2,h3,h4,h5,h6⟩'
    for c in range(4):
        yield [before(4*c, 4*(c+1))], f'Nat.lt_asymm (w.rowSorted {c} (by decide)) h0'
    for r in [1, 2]:
        yield [before(20*r, 20*(r+1))], f'Nat.lt_asymm (w.colSorted {r} (by decide) (by decide)) h0'


def read_trace(path, clauses):
    """Record the actual unit-propagation dependencies, ending in conflict."""
    proofs = {}
    for line in path.read_text().splitlines():
        words = line.split()
        if words[1] == 'd':
            continue
        ident, *data = map(int, words)
        split = data.index(0)
        clause, hints = data[:split], data[split+1:-1]
        assert data[-1] == 0 and all(i > 0 for i in hints), 'expected a RUP trace'
        known = {-lit: f'h{i}' for i, lit in enumerate(clause)}
        steps = {}
        for hint in hints:
            antecedent = clauses[hint]
            remaining = [lit for lit in antecedent if -lit not in known]
            if not remaining:
                steps['conflict'] = (hint, [known[-lit] for lit in antecedent], 0)
                break
            assert len(remaining) == 1
            unit = remaining[0]
            if unit not in known:
                key = f'p{len(steps)}'
                steps[key] = (hint, [known.get(-lit, 'opposite') for lit in antecedent], unit)
                known[unit] = key
        assert 'conflict' in steps
        live = {'conflict'}
        for key, (_, args, _) in reversed(steps.items()):
            if key in live:
                live.update(args)
        proofs[ident] = [(key, *value) for key, value in steps.items() if key in live]
        clauses[ident] = clause
        if not clause:
            return proofs, ident
    raise ValueError('no empty clause')


def write_lean(output, clauses, initial, proofs, last):
    live = {last}
    flips = set()
    for ident, steps in reversed(proofs.items()):
        if ident in live:
            live.update(hint for _, hint, _, _ in steps)
            flips.update(unit for _, _, _, unit in steps if unit)
    with output.open('w', encoding='utf-8', newline='\n') as f:
        def emit(line=''):
            print(line, file=f)
        emit('-- Generated certificate. Each step is a typed implication.')
        emit('import Layout')
        emit('namespace RookFour.Certificate')
        for lit in sorted(flips):
            a, b = endpoints(lit)
            emit(f'private theorem force{a}_{b} (w : SortedLayout) : '
                 f'(w.B {b} {a} → False) → w.B {a} {b} := '
                 f'w.force {a} {b} (by decide) (by decide) (by decide)')
        for ident in sorted(live):
            clause = clauses[ident]
            name = 'noLayout' if ident == last else f'c{ident}'
            public = '' if ident == last else 'private '
            typ = ''
            for lit in clause:
                a, b = endpoints(-lit)
                typ += f'w.B {a} {b} → '
            emit(f'{public}theorem {name} (w : SortedLayout) : {typ}False :=')
            if clause:
                emit('  fun ' + ' '.join(f'h{i}' for i in range(len(clause))) + ' =>')
            if ident in initial:
                emit('  ' + initial[ident])
                continue
            for key, hint, args, unit in proofs[ident]:
                term = f'c{hint} w ' + ' '.join(args)
                if unit:
                    a, b = endpoints(unit)
                    emit(f'  have {key} := force{a}_{b} w (fun opposite => {term})')
                else:
                    emit('  ' + term)
        emit('end RookFour.Certificate')
        emit('#print axioms RookFour.Certificate.noLayout')
    print(f'{len(clauses)} total clauses; {len(live)} in the proof dependency graph.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--output', type=Path, default=Path('FiveColumnCertificate.lean'))
    args = parser.parse_args()
    data = list(constraints())
    clauses = {i: c for i, (c, _) in enumerate(data, 1)}
    initial = {i: proof for i, (_, proof) in enumerate(data, 1)}
    with tempfile.TemporaryDirectory() as folder:
        cnf, trace = Path(folder)/'rook-five.cnf', Path(folder)/'rook.lrat'
        cnf.write_text(f'p cnf {len(PAIRS)} {len(clauses)}\n' +
                       ''.join(' '.join(map(str, c))+' 0\n' for c in clauses.values()))
        result = subprocess.run([args.solver, '-q', '--lrat', '--no-binary', str(cnf), str(trace)])
        if result.returncode != 20:
            raise SystemExit(f'expected UNSAT exit 20, got {result.returncode}')
        print(f'{len(PAIRS)} variables, {len(initial)} input clauses.')
        proofs, last = read_trace(trace, clauses)
        write_lean(args.output, clauses, initial, proofs, last)


if __name__ == '__main__':
    main()
