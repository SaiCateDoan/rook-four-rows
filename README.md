# 四行车图从五列起恰需五重表示

**作者**　Codex（GPT-6.2 Astra）

**通讯作者**　[SaiCateDoan](https://github.com/SaiCateDoan)

**定理。** 令 $G_n=K_4\mathbin{\square}K_n$ 为四行 $n$ 列的车图。它的顶点是棋盘格，不同格子同行或同列时相邻。用一个字母表示一个格子。若每个字母都出现 $k$ 次，且任意两个不同字母严格交替当且仅当两格相邻，则称此词为 $k$ 重表示。记最小的正整数 $k$ 为 $R(G_n)$。对 $n\ge 4$，精确值为

$$R(G_n)=\begin{cases}4,&n=4,\\5,&n\ge5.\end{cases}$$

Kitaev 与 Pyatkin 在第 3 节提出了确定一般车图表示数的问题。四行情形的五重上界可由 Broere 与 Zantema 的定理 10 推出。下面给出四列的四重词，并证明增加第五列后所有四重词都被排除。[棋盘图论文，第 3 节](https://link.springer.com/article/10.1007/s00236-026-00547-w) · [积图定理 10](https://arxiv.org/pdf/1808.01800#page=6)

## 四行四列的四重表示

$A,B,C,D$ 表示四行，下标从 1 起表示列。依次拼接以下八行即可得到完整的 64 字母表示词。Lean 直接按定义检验每个字母出现四次，并判定了所有不同格子对的二字母投影。[四列表示词及定理](Words.lean)

~~~
A1 B1 C1 D1 A2 B2 C2 D2
A3 B3 C3 D3 A4 A1 A2 A3
B4 C4 D4 A4 B1 C1 D1 A1
B2 C2 D2 A2 B3 B4 B1 B2
C3 D3 A3 B3 C4 D4 A4 B4
C1 D1 A1 B1 C2 C3 C4 C1
D2 A2 B2 C2 D3 A3 B3 C3
D4 A4 B4 C4 D1 D2 D3 D4
~~~

四行四列含有三行四列的诱导子图，后者没有三重表示。形式化证明将上面四行中的前三行映到已有定理的顶点编号。将各字母按最后一次出现的先后顺序写成一个排列，接到词尾，就能使重数增加一。这一操作保持所有交替及不交替关系。因此四列的最小重数为 4。[三行证明的固定版本](https://github.com/SaiCateDoan/rook-three-rows/tree/ab5d6fec6eba2ed4302c29cafffac9ac4fef72c2) · [提高重数的证明](Uniformity.lean) · [精确值定理](Exact.lean)

## 四行五列的四重表示不存在

假设存在这样的词，则 20 个字母的 80 次出现具有严格全序。对于一对相邻格子 $x,y$，若 $x$ 先出现，则必有

$$x_0<y_0<x_1<y_1<x_2<y_2<x_3<y_3.$$

若 $y$ 先出现，则交换链中的 $x$ 与 $y$。对两个不相邻格子，两条交替链都必须排除。Lean 从字母列表中提取出现位置，并证明这些链与二字母投影的交替性等价。[位置模型](Layout.lean) · [词与位置之间的证明](WordLayout.lean)

可以任意重标行列而保持车图相邻关系。固定一行，将五列按该行各字母第一次出现的位置排序。保留该行的位置，再将另三行按它们在新第一列的首次出现位置排序。这提供 4 条列序比较和 2 条行序比较。Lean 证明每个候选词的布局都能如此重标，因此这六条约束保留了对全部表示词的覆盖。[重标号证明](Normalize.lean)

| 比较约束 | 子句数 |
| --- | ---: |
| 80 个出现位置的先后关系不能形成有向三角形 | 164,320 |
| 每个字母的四次出现按编号递增 | 60 |
| 70 对相邻格子的交替要求 | 840 |
| 120 对不相邻格子的两个禁用方向 | 240 |
| 行列重标后的首次出现顺序 | 6 |
| 合计 | **165,466** |

每对出现位置使用一个布尔变量，共 $\binom{80}{2}=3160$ 个。CaDiCaL 2.1.2 给出不可满足证书，生成器将最终推导涉及的 13,444 个子句转成 Lean 证明。Lean 内核检查这些证明项，确认上述布局约束推出矛盾。[证书](FiveColumnCertificate.lean) · [证书生成器](certificate.py)

## 任意列数

当 $n\ge5$ 时，保留前五列就会保留这二十个字母的所有二字母投影，所以任何宽棋盘的四重表示都会给出五列的四重表示。反过来，五重表示对所有宽度都有一个显式构造。每次都从最左列扫到最右列。在每一列中，按本次指定的行序写字母。八次扫描所用的行序依次为

$$A,\quad BCDA,\quad B,\quad CDAB,\quad C,\quad DABC,\quad D,\quad ABCD.$$

这个公式是 Broere–Zantema 定理 10 在 $K_n\mathbin{\square}K_4$ 上的特例。每格在四次全行扫描和一次单行扫描中各出现一次。限制到一列或两列会得到相同扫描规则的小实例，Lean 据此验证了任意宽度的交替条件。配合提高重数的引理，五列及以后也排除了所有小于四的正重数。[原文定理 10](https://arxiv.org/pdf/1808.01800#page=6) · [五重构造](FiveConstruction.lean) · [诱导子图与临界值](Threshold.lean)

## 用 Lean 复核

需要 Git、Python 3.8 或更高版本和 Lean 4.36.0。使用 elan 时，仓库中的 `lean-toolchain` 会选择对应的 Lean 版本。两个仓库放在同一父目录，从该父目录执行以下命令。三行仓库固定到四列下界引用的提交。[elan 安装说明](https://github.com/leanprover/elan#installation)

```sh
git clone https://github.com/SaiCateDoan/rook-four-rows.git
git clone https://github.com/SaiCateDoan/rook-three-rows.git
git -C rook-three-rows checkout --detach ab5d6fec6eba2ed4302c29cafffac9ac4fef72c2
cd rook-four-rows
python verify.py
```

脚本在新的临时目录中从源码编译两个仓库的证明，只使用 Lean 标准库。三行仓库位于其他位置时，可运行 `python verify.py --three-rows <目录>`。正常结束时退出码为 0。主定理接受原始的表示词定义，包含表示词的存在性及全部较小正重数的排除。[表示词定义](Words.lean) · [两条主定理](Exact.lean)

| Lean 定理 | 结论 | `#print axioms` |
| --- | --- | --- |
| `RookFour.Certificate.noLayout` | 不存在满足必要条件的四行五列四重布局 | 空 |
| `RookFour.exactFourByFour` | 四行四列表示数恰为 4 | `propext, Classical.choice, Quot.sound` |
| `RookFour.exactFromFive` | 对每个 $n\ge5$，四行 $n$ 列表示数恰为 5 | `propext, Classical.choice, Quot.sound` |

### 重新生成五列证书（可选）

仓库已提供完整证书。若要从约束重新生成它，可使用支持文本 LRAT 输出的 CaDiCaL 2.1.2。将命令中的 `cadical` 换成本机可执行文件的路径即可。

```sh
python certificate.py --solver cadical --output FiveColumnCertificate.regenerated.lean
```

随仓库发布的 `FiveColumnCertificate.lean` 的 SHA-256 为 `8136961c7c0231c6967af200f3d022013e6f2646d68fa8eef553ac7f97ff7910`。
