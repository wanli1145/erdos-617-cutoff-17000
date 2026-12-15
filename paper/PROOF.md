# Erdős #617 的统一阈值上界 17000

**部分定理的证明稿，供复审。** 本文给出数学归约和有限证书的读法。形式化构建、公理清单和算术复核见 [README](../README.md)。

## 1　目标和证明路线

对整数 $r\ge3$，令 $\mathcal P(r)$ 表示下列命题。任取有 $r^2+1$ 个元素的有限集 $X$，任取映射
$$
 c:\binom X2\longrightarrow\{1,\ldots,r\},
$$
均存在 $S\subset X$ 和颜色 $j$，使 $|S|=r+1$，且 $S$ 内任意两**不同**点之间的边颜色均不等于 $j$。边是无序对，允许颜色未被使用。用定义在所有对称二元组上的函数表述时，对角线取值无关。

[Erdős #617](https://conjectures.io/problems/erdos617-erdos-617) 要求对全部 $r\ge3$ 成立。[常数问题 101a](https://teorth.github.io/optimizationproblems/constants/101a.html) 取使 $\mathcal P(r)$ 对所有 $r\ge m$ 成立的最小整数 $m\ge3$，记为 $R$。本文目标是
$$
 \forall r\ge17000,\quad \mathcal P(r).
$$
它将给出 $R\le17000$。较小参数仍须另行处理。

基线采用 Rob Sneiderman 的 [20000 版论证](https://github.com/Robby955/erdos-617-fixed-cases/blob/8936756814f61542811d4b2652d630baee9da950/cutoff-20000/Argument.md) 及[对应源码](https://github.com/Robby955/erdos-617-fixed-cases/tree/8936756814f61542811d4b2652d630baee9da950/cutoff-20000)。枢轴思路可追溯到 [Jack Larmer](https://github.com/jacklarmer/erdos-617/blob/7e4ea144cb951fffea8f8f923d44999d8ae58ebc/cutoff8.md)，分数匹配与联合 Turán 估计沿用 [André Röhrig 的工作](https://github.com/AndreRoehrig/optimization-constants-certificates/tree/08f9d3795bdcbfa2bdba6e7b618c4f0b4083fdf8/balanced-coloring-200000)。下文把未更改的较长引理按所用形式列出并标注生成后的源码位置。

反证的最后一步是给同一批行内缺边算出互相矛盾的上下界。为此要控制一个指定点或两个同行指定点能否扩张成 $r+1$ 个独立顶点。与 20000 版相比，本文重新选取了两行初始亏量的整数参数和秩表，并改动四处估计。

| 节 | 改动 | 进入后续证明的位置 |
|---|---|---|
| 4 | 用统一列负载上界限制加权亏量 | 四套负载参数的 `R` 字段 |
| 5 | 对重块逐块估计轻团交叉边，求和时保留块大小偏差的符号 | 特殊轻行费用上界 $G$ |
| 8 | 单点来自轻行时，将其他重块得到的信用与轻行费用合计 | `l1`、`l1small` |
| 9 | 双点时按普通轻行是否产生正费用分支 | `tfinal`、`tpaid` |

### 枢轴与基本计数

假定有反例。每一色图的独立数、团数都至多为 $r$，因为 $r+1$ 个独立点避开该色，而 $r+1$ 个同色团顶点避开其他颜色。取边最少的颜色，其平均度至多 $r$。沿用枢轴团引理（`project/lean/Cutoff298/Pivot.lean`） `pivot_clique`，在 $r^2+1$ 个顶点、平均度至多 $r$、独立数至多 $r$ 的条件下得到 $r$ 点同色团 $P_0$。

称相等或相邻为接触。对其余 $r-1$ 种颜色，$P_0$ 都是独立集。任一外点都须在每种这样的颜色下与 $P_0$ 有至少一个接触，否则可加入该独立集。外点到 $P_0$ 只有 $r$ 条边，所以至多一种颜色有两次接触，其余各一次。因 $r^2+1-r<(r-1)(r+1)$，有一种颜色的双接触点至多 $r$ 个。固定这张色图 $\Gamma$。某点所接触的枢轴称为它的支撑，枢轴自身只支撑自己。记双支撑点集为 $D_0$，支撑集恰为 $\{i\}$ 的点集为 $C_i$。$C_i$ 是团，否则其中两个非邻点可替换枢轴 $i$，得到更大的独立集。于是
$$
 d_i=r-|C_i|\ge0,\qquad \sum_{i\in P_0}d_i=|D_0|-1<r .
$$
详见 Supports（`project/lean/Cutoff298/Supports.lean`）。

任意点集 $T$ 中，每一种其他颜色都至少出现 $|T|-r$ 条边，因为每条边删去一个端点即可消去该色。因此 $T$ 内在 $\Gamma$ 中的无序缺边至少为 $(r-1)(|T|-r)$。令
$$
 \rho=1/r,\quad e=1/17000,\quad u(T)=\rho|T|,\quad
 W(T)=2\rho^2\,\#\big\{\{x,y\}\subseteq T : x\ne y,\ xy\notin E(\Gamma)\big\}.
$$
这个对每个子集都成立的界写成
$$
 \frac{W(T)}2\ \ge\ (1-\rho)(u(T)-1). \tag{1}
$$
记 $c_T(y)$ 为 $T$ 中接触 $y$ 的点的质量，$\mu_T(y)=u(T)-c_T(y)$。对不交集 $C,T$，记其间的边数乘 $\rho^2$ 为 $E(C,T)$。

## 2　两行初始亏量从 $0.16$ 提至 $0.162$

设 $m_1,m_2$ 是不同枢轴上最大的两个整数亏量，按非增序排列。目标是
$$
 10000(m_1+m_2)>1620r. \tag{2}
$$
下面说明如何在 Sneiderman 的整数模板上取得这个保证。

### 交换与计数判据

把在团 $C_i$ 中不接触指定点的顶点称为该点在第 $i$ 行的空位。对 $C_i\cup C_j$ 使用 (1)，两团之间的边数至多 $r+d_i d_j$。因此若正整数 $p$ 满足 $p^2>r+m_1m_2$，任意不同两行中各有至少 $p$ 个候选时，能从中各取一个彼此不接触的顶点。

暂时忽略一组枢轴 $F$。若独立集 $X_0$ 的大小超过剩余枢轴数，且在每个被忽略的团中有至少 $p$ 个对 $X_0$ 的公共空位，则出现矛盾。为看清这一点，取极小的 $Y_0\subseteq X_0$，使其剩余支撑集 $J$ 满足 $|J|<|Y_0|$。删去任一点便知 $|J|=|Y_0|-1$，且 $J$ 中每个枢轴至少支撑 $Y_0$ 中两点，否则还能删点。总支撑次数至多 $2|Y_0|$，所以 $Y_0$ 用到的被忽略枢轴至多两个。对这零、一或两个枢轴各补一个公共空位，两行时用前段的非接触选择。所补顶点各自仅有其本行支撑。最后补入所有未用枢轴，便有超过 $r$ 个独立点。

忽略全部枢轴并取单点，知每点可分配到一行，在相应团中有少于 $p$ 个空位。$C_i$ 内点保留在本行，所得分区记为 $B_i^0$。对第 $i$ 行取 $d=d_i$ 和整数 $H,K_0$，把不属于 $B_i^0$ 且在 $C_i$ 中空位数至多 $H$ 的点标记在 $M_i$ 中。若每行满足
$$
 2(H+1)\ge r-d+p,\qquad H\ge p,
$$
则任一行内缺边必有一个端点在某处被标记。否则两端点在每个别的团中各有至少 $H+1$ 个空位，公共空位至少 $2(H+1)-(r-d)\ge p$，仅保留本行枢轴即与上一段矛盾。这里 $H,d$ 取所考察的别的团的参数。见 DeficitAssign（`project/lean/New617/DeficitAssign.lean`）。

再选各行共用的整数 $A_0$，对每个 $d$ 要求
$$
 \begin{aligned}
 (2q+J)(J+1)&<2(r-1)(J+1-d)
 &&\text{对 }(q,J)=(p,A_0),(H,K_0),\\
 2p+3A_0+K_0+2H+2&\le 2r. \tag{3}
 \end{aligned}
$$
设 $a_0=|B_i^0\setminus C_i|$、$b_0=|M_i|$。若团外 $J+1$ 点各有至多 $q$ 个空位，把它们并入团，缺边至多 $q(J+1)+J(J+1)/2$，与 (1)、(3) 冲突。分别应用得 $a_0\le A_0,\ a_0+b_0\le K_0$。令 $e_i$ 为 $B_i^0$ 内缺边数。对 $B_i^0\cup M_i$ 用 (1) 并扣掉所有可能涉及标记点的缺边，得
$$
 e_i\ge(r-1)(|B_i^0|-r)+b_0\left(r-1-H-a_0-\frac{b_0-1}{2}\right)
 \ge (r-1)(|B_i^0|-r)+b_0(p+A_0).
$$
末步用 $2a_0+b_0\le A_0+K_0$ 和 (3)。另一方面，每个点在自己的行中至多有 $p+A_0$ 个空位。每条缺边至少有一个被标记的端点，所以 $\sum_i e_i\le(p+A_0)\sum_i |M_i|$。上式求和却多出 $r-1$，矛盾。见 DeficitBalance（`project/lean/New617/DeficitBalance.lean`）。

### 整数证书

沿用 DeficitLinear.ninth（`project/lean/New617/DeficitLinear.lean`） 的第一次应用，得 $m_1>r/9$。其中假设 $d\le\lfloor r/9\rfloor$，取
$p=\lfloor r/9\rfloor+5,\ A_0=\lfloor0.138r\rfloor,\ H=\lfloor(r-d+p-1)/2\rfloor,\ K_0=d+\lfloor0.24r\rfloor$。
假设 (2) 失败，则 $10000m_1/r$ 落在下表某个闭区间 $[l,u]$。表中 $w_0,\alpha,\kappa$ 均为整数。

| $l$ | $u$ | $w_0$ | $\alpha$ | $\kappa$ |
|---:|---:|---:|---:|---:|
|1111|1314|822|1566|2827|
|1314|1401|660|1646|3074|
|1401|1449|569|1688|3221|
|1449|1480|509|1715|3320|
|1480|1502|465|1734|3390|
|1502|1519|431|1748|3447|
|1519|1534|402|1760|3504|
|1534|1548|373|1772|3551|
|1548|1562|345|1783|3606|
|1562|1577|313|1795|3658|
|1577|1596|273|1810|3733|
|1596|1620|212|1826|3747|

令 $b=10000$，$S_0=\lfloor b^2/17000\rfloor+1=5883$。每行所需的整数比较为
$$
 \begin{gathered}
 u\le\alpha,\quad u+w_0+2\le b,\qquad u(1620-l)+S_0\le w_0^2,\\
 (2(w_0+1)+\alpha)(\alpha+1)<19998(\alpha-u),\\
 (b+w_0+\kappa)(u+\kappa+1)<19998\kappa,\qquad
 3w_0+3\alpha+\kappa+4\le b .
 \end{gathered}
$$
取 $p=\lceil w_0r/b\rceil,\ A_0=\lfloor\alpha r/b\rfloor,\ H=\lfloor(r-d+p-1)/2\rfloor,\ K_0=d+\lfloor\kappa r/b\rfloor$。由 $bm_2\le(1620-l)r$ 及 $b^2<S_0r$，有 $r+m_1m_2<p^2$。又 $d+p+1\le r$，故 $p\le H$，并有 $r-d+p\le 2(H+1)$。

为核对 (3)，将 $2q+J,\ J+1,\ J+1-d$ 依次除以 $r/b$。前两量的上界及第三量的下界，对第一组分别为 $2(w_0+1)+\alpha,\alpha+1,\alpha-u$，对第二组分别为 $b+w_0+\kappa,u+\kappa+1,\kappa$。第二组首项用 $2H\le r-d+p-1$ 及 $p-1\le w_0r/b$。再用 $b(r-1)\ge9999r$ 即得两处严格比较。最后，$2p+3A_0+K_0+2H+2\le r+3p+3A_0+\lfloor\kappa r/b\rfloor+1\le2r$。交换判据产生矛盾，推出 (2)。对应文件为 StrongPair（`project/lean/New617/StrongPair.lean`） 和[整数参数](../cert/seed.json)。

## 3　同秩重试与重行的增长

从此使用归一化亏量 $a_i=d_i/r$。一张计划表给定 $N_*,A,a$，要求存在 $N_*$ 个枢轴组成的集合 $T$，满足
$$
 \sum_{i\notin T}a_i\le A,\qquad a_i\le a\quad (i\notin T).
$$
求和及补集均相对于 $P_0$。由 (2)，有固定的两行 $Q$，其外部亏量严格小于 $0.838$。

[28 张计划表](../cases.txt) 的前 26 张均在 $N_*=18$ 处重试。设已知某个至多 18 行的集合外部亏量小于本表的 $A$。选亏量最大的 18 行，外部总额仍小于 $A$。若本表失败，外面有一行亏量大于 $a$，所选 18 行也都大于 $a$。这 19 行中至少 17 行不属于 $Q$。从中挑 16 行加到原来的 $Q$ 上，得到新的 18 行集合，其外部亏量严格小于
$$
 A_{\rm next}=0.838-16a. \tag{4}
$$
每次都从同一对 $Q$ 重新计算，故即使不同次挑选的行有重叠，也没有重复扣减。首张 $a=0.012023438$，下次 $A=0.645624992$。第 26 张 $a=0.047943314$，再失败可取 $A=0.070906976$。

最后两步保留上一轮的整个集合。第 27 张仍取 18 行。若失败，必须有一个外部亏量大于 $0.047968529$。添加该行得到 19 行，外部总额小于 $0.022938447$。若第 28 张仍失败，添加亏量大于 $0.047968627$ 的一行，余量将严格小于 $-0.025030180$，与非负性冲突。故至少一张表成功。见 RankCredit（`project/lean/New617/RankCredit.lean`） 与 Selector（`project/lean/New617/Selector.lean`）。

固定成功表后，从 $T$ 开始增加重行。若某个外部枢轴 $i$ 加入时，新纳入的双支撑点质量超过给定 $m$，则加入 $i$。新纳入指其两个支撑现在都在重行之中，原来未同时在内。每一步新纳入的集合不相交。[增长区间表](../profiles.txt) 把行数分成相接的整数区间 $[N,K]$，每段给出质量 $m$ 和入段累计量 $p_0=\texttt{paid}$。这里 $N$ 是本段起点，可能大于计划表的初始秩 $N_*$。若跨完整段仍未停止，则下一段下界可取 $p_0+m(K+1-N)$。每张表跨完所有段的下界须严格大于 $1$，而 $u(D_0)\le1$。故在某段、某个 $N\le k\le K$ 停止，内部双支撑点质量至少 $p_0+m(k-N)$，剩余每行新纳入量至多 $m$。这是 Rank.grow（`project/lean/New617/Rank.lean`） 的归纳内容。

## 4　轻行分配与加权亏量上界

### 沿用的分配引理

剩下的轻行指标记为 $L$，$|L|+k=r$。固定增长停止时的区间，以下符号均指该区间的参数及比较条件（`project/lean/New617/Config.lean`）。$P$ 是轻行扩充系数，$V$ 是候选质量阈值。按 Frame（`project/lean/New617/Frame.lean`） 的分配引理，可以把轻团扩充为互不相交的行 $B_i\supseteq C_i$，另有互不相交的待替换点集 $W_i$。置
$$
 Y=X\setminus\bigcup_{i\in L} B_i,\quad d=u(Y)-k,\quad
 b_*= \max(0,-d),\quad m_i=u(W_i).
$$
本节以后用到以下结论。

* $u(B_i)\le1-a_i+Pa_i$，$y\in B_i$ 时 $\mu_{C_i}(y)\le V$，且 $i$ 支撑 $y$。若 $\mu_{B_i}(y)\ge\sigma$，其轻支撑仅为 $i$。
* $y\in Y$ 的每个轻支撑 $i$ 都满足 $y\in W_i$，因此至多一个。对 $y\in W_i$ 有 $\mu_{C_i}(y)>w$。
* $0\le m_i\le m,\ 0\le a_i\le a,\ \sum_{i\in L}a_i\le A,\ -\eta\le d\le1$。还保留
$$
 \sum_{i\in L}(a_i+m_i)\le 1-p_0-m(k-N)+d. \tag{5}
$$

为解释 (5)，记 $X_i=B_i\setminus C_i$。按分配构造，所有 $X_i,W_i$ 与已纳入重行的双支撑点互不相交，均由 $D_0$ 提供，故 $\sum_i(u(X_i)+m_i)\le 1-p_0-m(k-N)$。又有 $d=\rho+\sum_i(a_i-u(X_i))$。代入即得 (5)，并得 $-d\le(P-1)\sum_i a_i$。用总额 $A$ 或 (5) 的 $\sum a_i\le1-p_0+d$ 即得
$$
 b_*\le \min\big((P-1)A,(P-1)(1-p_0)/P\big)\le\eta .
$$

### 四套负载参数

对每套 `Scale` 记每行列负载上界为
$$
 M_i=\max(h a_i+B m_i,\ b m_i),\qquad M_i\le M .
$$
这里 $B,b,h,M$ 属于当前 `Scale`，避免与集合 $B_i$ 混淆。四套配置 $(j,\ell)$ 依次取 $(0,4.53),(0,6.0157),(1,1),(2,1)$，分别对应 `coarse, base, single, two`。$j$ 为指定点数，$\ell$ 为放大倍数，且 $\ell M\le1$。定义
$$
 Q(v)=q_0+bv,\qquad T(v)=t_0+c_0v,\qquad \mathcal R(v)=R_0+Bv .
$$
常数 $q_0,t_0,c_0,R_0$ 对应 `Scale` 的 `q,t,c,R`。当 $v\ge0,\ d\le v$ 时所需三个界为
$$
 \sum_i M_i\le Q(v),\qquad k+j+\ell\sum_iM_i\le T(v),\qquad
 \sum_i M_i a_i\le a\mathcal R(v). \tag{6}
$$
前两式分别由 $M_i\le\max(h,b)a_i+b m_i$、$\ell M_i\le c_0(a_i+m_i)$ 和 (5) 推出。第二式的右方估计关于 $k$ 是仿射式，在 $N,K$ 处取上界即可。

**改动一，限制第三式的截距。** 先说明旧界。由 $0\le B\le b$、$(b-B)m\le ha$，有 $b m_i\le Bm_i+ha$。将两种负载分别乘 $a_i$，均不超过 $a(ha_i+Bm_i)$。故
$$
 \sum_i M_i a_i\le a\left[B(1-p_0)+\max(0,h-B)A+Bv\right].
$$
另一方面，逐行有 $M_i a_i\le M a_i$，所以 $\sum_i M_i a_i\le MA$。由于 $Bv\ge0$ 且 $a>0$，可取
$$
 R_0=\left\lceil\min\left\{B(1-p_0)+\max(0,h-B)A,\ \frac{MA}{a}\right\}\right\rceil_{12}. \tag{7}
$$
$\lceil\cdot\rceil_{12}$ 表示向上取到 $10^{-12}$ 的整数倍。若 $MA\le aR_0$，第二个界直接足够。否则 `Fits.cr` 和 `Fits.cr'` 都必须走原仿射分支，原仿射估计给出结论。此处只缩小截距，$Bv$ 原样保留。证明见 Loads.deficitLoads（`project/lean/New617/Loads.lean`）。

## 5　重块分区与轻团交叉边

### 从加权估计到分区

定义 $\Phi(T)=2u(T)-u(T)^2+W(T)$，$\beta_0=\Phi(Y)-k$。对 $0\le q_i\le1$ 令
$$
 \mathcal I(q)=2\sum_i q_i E(C_i,Y)+\sum_{i\ne j}q_iq_j E(C_i,C_j).
$$
第二项按有序对求和。沿用 Weighted（`project/lean/New617/Weighted.lean`） 和 Energy.moment（`project/lean/New617/Energy.lean`） 的联合 Turán 估计。当 $k+\sum q_i\le T$ 时，
$$
 \mathcal I(q)\le\beta_0+\left(d-\sum_i q_i a_i\right)^2+e(T^2-N). \tag{8}
$$
无指定点时，分数匹配给出的有序冲突费用 $J$ 满足 $\ell J\le\mathcal I((\ell M_i)_i)$，而独立集的容量限制给出 $\beta_0\le2J$。两套配置的 $J$ 可以不同。

简述如何应用 (6)。若 $d>x$，则 $x<d\le1$。用 `base` 配置取 $v=d,\ell=6.0157$，并用整数 Turán 下界 $\beta_0\ge2d-d^2-eK(K+1)$，得
$$
 (\ell-2)(2d-d^2-eK(K+1))
 \le 2\left[\max\left(d^2,(\ell a\mathcal R(d))^2\right)+e(T(d)^2-N)\right].
$$
左方减右方的每一个分支均为凹二次式。区间两端 $x,1$ 的 `bx,bx',b1,b1'` 要求严格反向不等式，排除这种情形。于是 $d\le x\le0.043$。

对 $d\le0$ 取 $v=0$，(8) 的平方项至多 $(\eta+\ell a\mathcal R(0))^2$。对 $0\le d\le x$ 取 $v=x$，平方项至多 $\max\{x^2,(\ell a\mathcal R(x))^2\}$。Base.smallMoment（`project/lean/New617/Base.lean`） 由此对 `coarse`、`base` 分别得到 $\ell J\le\beta_0+2U_{\rm raw}$、$\ell J\le\beta_0+2U_b$。

接下来使用 Sneiderman 的分区和收缩引理（`project/lean/New617/Refined.lean`） `state`。说明其输入是为了避免把较小的收缩后费用提前使用。先以 $4.53$ 倍配置和 $U_{\rm raw}\le0.033$ 取得 $k$ 块分区，并在这些块数固定的分区上极小化内部缺边。此时缺边质量和至多 $U_{\rm raw}$。由 (1) 及
$$
 U_{\rm raw}\le(0.06-\eta)(1-e),\qquad U_{\rm raw}\le0.035(1-e)
$$
得到各块质量在 $[0.94,1.035]$ 内。再用 Shrink（`project/lean/New617/Shrink.lean`） 的收缩估计，把上界降至 $0.55U_{\rm raw}\le U$。在同一分区上用 $6.0157$ 倍估计与 `mult,fee,bet` 取得 $\beta_0\le\bar\beta$，其中 $\bar\beta$ 是表内 `β`。所得重块记为 $H_1,\ldots,H_k$，满足
$$
 \bigsqcup_j H_j=Y,\qquad \sum_j W(H_j)/2\le U,\qquad
 \mu_{H_i}(y)\le\mu_{H_j}(y)\quad(y\in H_i,\ j\ne i). \tag{9}
$$
最后一式因移动单个顶点不能减少缺边总数。至此使用的收缩论证没有依赖下文的轻团交叉边估计。

### 改动二，保留块大小偏差的符号

固定一个轻团 $C_i$，记 $a_i=1-u(C_i)$，$t_j=u(H_j)$。团内无缺边，在 $C_i\cup H_j$ 中展开 (1) 得
$$
 (1-\rho)(t_j-a_i)\le W(H_j)/2+(1-a_i)t_j-E(C_i,H_j).
$$
于是
$$
 E(C_i,H_j)\le W(H_j)/2-a_i(t_j-1)+\rho(t_j-a_i).
$$
同一个 $a_i$ 对所有块都相同。先求和再估计，$\sum_j(t_j-1)=d$，所以
$$
 E(C_i,Y)
 \le \frac12\sum_j W(H_j)-a_i d+\rho(u(Y)-ka_i)
 \le U+a\eta+e(K+x). \tag{10}
$$
最后用 $0\le a_i\le a,\ -\eta\le d\le x,\ k\le K,\ \rho\le e$。这一顺序使正负偏差能够相消。

Sharp.sharpG（`project/lean/New617/Sharp.lean`） 也保留旧界。为核对它，取 $z=d-a_i$，在 $Y\cup C_i$ 质量为 $k+1+z$ 处使用两条整数切线，再用 $\Phi(C_i)=1-a_i^2$，得
$$
 2E(C_i,Y)\le\beta_0+d^2-2da_i+\rho k(k+1)
                  -\max(0,2z(1-\rho(k+1))).
$$
这里轻团存在保证 $k+1\le r$。若 $d\le0$，则 $d^2-2da_i\le\eta^2+2\eta a$。若 $0\le d\le a_i$，该项非正。若 $d\ge a_i$，则 $d^2-2da_i\le dz$，且 `g1` 给出 $d\le x\le2(1-e(K+1))$，可由末项抵消。故可选
$$
 G=\left\lceil\min\left\{
 \frac{\bar\beta+\eta^2+2\eta a+eK(K+1)}2,\ U+a\eta+e(K+x)
 \right\}\right\rceil_{12}.
$$
此即 `g0` 的两个分支。若只有一个特殊轻行 $i$，其他参与匹配的轻行权 $w_j$ 满足 $0\le w_j\le M_j$。由 (1) 对两个团的估计，
$E(C_i,C_j)\le a_i a_j+\rho$（$i\ne j$）。用单点配置的 (6)，
$$
 E(C_i,Y)+\sum_{j\ne i}w_j E(C_i,C_j)
 \le G+a^2\mathcal R_1(x)+eQ_1(x)\le W_* . \tag{11}
$$
$W_*$ 对应标量 `W`，与集合函数 $W(T)$ 区分。

## 6　信用与行内缺边的下界

现在有恰好 $r$ 行，分别是 $B_i$ 和 $H_j$。某行 $T$ 可向外点 $y\notin T$ 记一笔非负数 $c^*_T(y)$，称为信用。未达到下列门槛或 $y\in T$ 时信用为零。达到门槛的外点组成 $A_T$。

* 轻行 $B_i$ 的门槛为 $c_{C_i}(y)\ge\lambda$，信用为 $c_{C_i}(y)-\xi$。
* 对重块 $H_j$，令
$$
 z_j=u(H_j)-1,\quad s_j=W(H_j)/2-(1-\rho)z_j,\quad
 h=2\sigma-e,\quad \delta_j=z_j+e+s_j/h .
$$
门槛为 $c_{H_j}(y)\ge\sigma+\delta_j$，信用为 $c_{H_j}(y)-\delta_j$。

这里 $0<h<1$，且 $0<\theta\le\lambda-\xi-e,\ \lambda-\xi<\sigma$。重块的自适应折扣沿用 20000 版 Credits（`project/lean/Cutoff298/Credits.lean`）。记 $F(y)=\sum_T c^*_T(y)$，$Z(y)=\mu_{T_y}(y)$，其中 $T_y$ 是 $y$ 所在行。若 $F(y)<Z(y)$，称 $y$ 为亏费点。

### 两个可用的折扣界

由 (1) 得 $s_j\ge0$。对任一重块指标集 $J$，写 $s=\sum_{j\in J}s_j,\ z=\sum_{j\in J}z_j$。分别用全部块及所选块的 (9)，得
$$
 s\le U+(1-\rho)b_*,\qquad s\le U-(1-\rho)z .
$$
又 $U+\eta\le h(\gamma-e)$，且 $b_*\le\eta$，故
$$
 U+(1-\rho)b_*\le h(\gamma-e-\eta+b_*).
$$
因此
$$
 \delta_j\le z_j+\gamma-\eta+b_*,
 \qquad
 \sum_{j\in J}(z_j+2s_j/h)\le2(\gamma-e)-2\eta+b_*. \tag{12}
$$
第二式取 $z\le-b_*$ 时直接用 $s$ 的第一界。若 $z\ge-b_*$，用第二界，$z+2(U-(1-\rho)z)/h$ 随 $z$ 不增，因为 $h\le2(1-\rho)$。代入 $-b_*$ 即可。单块和两块均可用 (12)。

### 信用为什么能从缺边数中扣出

Arrival.allowed（`project/lean/New617/Arrival.lean`） 所给的逐点界为
$$
 c^*_T(y)+\mu_T(y)+\frac{u(A_T)-\rho}{2}\le1-\rho\qquad(y\in A_T). \tag{13}
$$
给出其计数理由。若外点集 $A$ 对集合 $C$ 的接触量均至少为 $c$，将 (1) 用于 $C\cup A$，以 $u(A)(u(A)-\rho)/2$ 估计 $A$ 内缺边质量，得
$$
 u(A)\left(1-u(C)+c-\rho/2-u(A)/2\right)
 \le W(C)/2-(1-\rho)(u(C)-1). \tag{14}
$$
轻行若 $u(A_T)>q$，可截取质量在 $(q,q+\rho]$ 的子集。对 $C=C_i,c=\lambda$ 用 (14)，左方至少为 $q(a_i+\lambda-e-q/2)$。确实，`qfull` 与 $0<q<1$ 给出 $\lambda-e-q/2>0$，还给出 $q(a_i+\lambda-e-q/2)>a_i$，与右方 $(1-\rho)a_i$ 冲突。故 $u(A_T)\le q$，结合 $u(B_i)\le1+(P-1)a_i$、$\xi\ge q/2+a(P-1)+e$ 即得 (13)。

重块若 $u(A_T)>2(\delta_j-z_j)-\rho$，截取刚超过此非负数、至多多出 $\rho$ 的子集。对 $C=H_j,c=\sigma+\delta_j$ 用 (14)，左方至少为
$$
 (2(\delta_j-z_j)-e)(\sigma-e/2)=s_j+e(\sigma-e/2)>s_j ,
$$
也矛盾。代回即得 (13)。

最后对 $T\cup A_T$ 用 (1)，扣除跨集合缺边 $\rho\sum_{y\in A_T}\mu_T(y)$ 和 $A_T$ 内缺边上界，再用 (13)，得
$$
 W(T)/2\ge (1-\rho)(u(T)-1)+\rho\sum_y c^*_T(y).
$$
各行的 $A_T$ 可以重叠，每次都只计算相应行的信用。利用 $\sum_T u(T)=r+\rho$，得到
$$
 \sum_T W(T)/2\ge(1-\rho)\rho+\rho\sum_y F(y). \tag{15}
$$

## 7　扩张一个或两个指定点的通用判据

以下沿用 20000 版的分数匹配和平均论证。指定一个 $j$ 点独立集 $R_*$，$j=1,2$。再选若干行，使行数加 $j$ 等于 $r+1$。轻行从 $C_i$ 中选代表，重行从 $H_i$ 中选代表。所用轻团必须与 $R_*$ 不交，每个指定点至多由一个所用轻行支撑。称支撑至少一个指定点的所用轻行为特殊行，其他所用轻行为普通行，指标集记为 $O$。不接触任何指定点的候选点称为安全点。

从本节起，以指定点数 $j=1,2$ 为下标的 $D_j,M_j,C_j$ 分别表示相应 `single` 或 `two` 的 `D,M` 字段及表内数值 `C1,C2`。行指标下的 $C_i$ 仍表示轻团。$D$ 是匹配后候选质量的下界。

1. 每个特殊轻团安全质量至少为 $f>0$。
2. 每个所用重块安全质量至少为 $D+D_j-b_*$，两个不同所用重块合计至少为 $D+E+D_j-b_*$，其中 $D,E>0$。
3. 对普通行，已有上界
$$
 \sum_{y\in R_*}\sum_{i\in O}\big(c^*_{B_i}(y)-\theta\big)_+\le c-\theta .
 \tag{16}
$$
这里 $(t)_+=\max(t,0)$。一般可取 $c\ge\max\{\theta,\sum_{y\in R_*}F(y)\}$，因为非负数的这些正部之和不超过先求和再扣一次 $\theta$ 所得的正部。

记 $P_*$ 为特殊轻团与 $Y$ 的交叉费用加上它们与普通轻团的加权交叉费用。若对所有允许的 $P_*$ 都有
$$
 \frac{C_j-P_*}{E}+\frac{P_*}{f}+M_j(c-\theta)
 +\frac{D\binom j2 g}{f^2}<D , \tag{17}
$$
则与反例假设矛盾。下面说明各项的来源。

**匹配损失。** 对普通行，每个指定点至多屏蔽质量 $\lambda$ 的邻点，屏蔽后剩余接触量至多 $(c^*_{B_i}(y)-\theta)_+$。接触不超过门槛时全部屏蔽，其余情形屏蔽大于 $\lambda-\rho$ 的质量，用 $\theta\le\lambda-\xi-e$。见 Block（`project/lean/Cutoff298/Block.lean`）。对于从 $Y$ 取出的代表，若它接触某普通轻行的枢轴，就须在该轻团中另找一个不接触它且未被屏蔽的代表。其待替换集合是第 4 节的 $W_i$。

Loads.serve（`project/lean/New617/Loads.lean`） 和 Route（`project/lean/New617/Route.lean`） 的匹配引理使用每行候选数分布及 `Fits.small,large`，在总屏蔽质量至多 $j\lambda$ 时给出分数替换。每列负载至多 $M_i$，对 $Y$ 各点保留权 $t_y\in[0,1]$，总损失满足
$$
 \rho\sum_{y\in Y}(1-t_y)
 \le\sum_{i\in L}\left(a_iD_j/A-(u(B_i)-1)_+\right)\le D_j-b_* .
$$
其中 $(P-1)A\le D_j$ 保证每行可扣除全部超额，且 $\sum_i(u(B_i)-1)_+\ge b_*$ 由总质量恒等式得到。重块互不相交，故条件 2 中任何一个或两个块的安全点合计只扣除一次这个损失。保留后每块至少有 $D$，每两块合计至少有 $D+E$。

**联合费用。** 令 $X_*$ 为重块间有序交叉费用加普通行分数替换的有序冲突费用。由 (9) 和 $\Phi$ 的定义，前者等于
$\sum_i W(H_i)-\beta_0-\sum_i(u(H_i)-1)^2$，至多 $2U-\beta_0$。在 (8) 中让特殊行权为 1，普通行权为对应的 $M_i$，其他为零。因特殊行至多 $j$ 条，(6) 给出 $\sum q_i a_i\le a(\mathcal R_j(x)+j)$ 和 $k+\sum q_i\le T_j(x)$。表中 `s0,s1,t0,t1` 要求
$$
 2U+\max\{x^2,(\eta+a(\mathcal R_j(x)+j))^2\}
   +e(T_j(x)^2-N)\le2C_j .
$$
展开 $\mathcal I$，普通行部分支配替换冲突，特殊行与其余部分贡献 $2P_*$，特殊行彼此间贡献非负。与重块界相加抵消 $\beta_0$，即
$X_*/2+P_*\le C_j$。见 Fee.spend（`project/lean/New617/Fee.lean`）。

**平均选择。** 各重块按安全点保留权归一化取代表。若两块的分母为 $u_1,u_2$，则 $(u_1-D)(u_2-D)\ge0$ 和 $u_1+u_2\ge D+E$ 给出 $u_1u_2\ge DE$。特殊行从安全点均匀取代表，普通行按上述分数替换选择。没有接触所选点的普通枢轴可以直接使用。由列界和 (16)，普通替换与指定点之间的未归一化费用至多 $M_j(c-\theta)$。特殊团之间每对交叉边质量至多 $g$。Sampling（`project/lean/New617/Sampling.lean`） 和 Extend（`project/lean/New617/Extend.lean`） 的条件平均引理于是给出总冲突数上界
$$
 \frac{X_*}{2DE}+\frac{P_*/f+M_j(c-\theta)}{D}
     +\binom j2\frac{g}{f^2}.
$$
条件平均允许同一普通枢轴被多个已选顶点要求替换，最终该行只取一个代表。代入联合费用，(17) 使上界小于 1。冲突数为非负整数，故存在无冲突的选择，得到 $r+1$ 个独立点。

**有限端点化。** 单点时 $0\le P_*\le W_*\le C_1$，其中第一处上界来自 (11)。(17) 关于 $P_*$ 仿射，故只验 $0,W_*$ 两个端点，称为 `OneTest`。若 $D,E,f,c$ 对同一参数均仿射，分母在两端为正，则两个测试左方减右方均为凸函数，因为两项倒数的系数非负。因此只需检查参数区间两端。双点时如果 $E\le f$，则 $P_*\ge0$ 已足以让最坏情形落在 $P_*=0$。

## 8　单点结论及轻行抵扣

要证每个亏费点 $y$ 满足 $Z(y)<\sigma$。反设 $z=Z(y)\ge\sigma$，有 $F(y)<z$。指定 $y$，保留所有 $r$ 行。为便于下文，记 $B_*=1-\gamma,\ H_*=1-a-\xi$。

### 改动三，指定点来自轻行

设 $y\in B_i$。由第 4 节，$y$ 唯一的轻支撑为 $i$，并且
$$
 \sigma\le z\le V+aP=:z_{\max},\qquad
 \mu_{C_i}(y)\ge z-aP>w .
$$
后一式来自 $B_i\setminus C_i$ 质量至多 $aP$。由团性 $y\notin C_i$，所以全部所用轻团均与指定点不交。取 $f=z-aP$。

记 $L_y=\sum_{i\in L}c^*_{B_i}(y)$。对每一重块 $H_j$ 都有
$$
 L_y+c^*_{H_j}(y)\le F(y)<z .
$$
若达到重块信用门槛，$c_{H_j}(y)\le z-L_y+\delta_j$，若未达到，则 $c_{H_j}(y)\le\sigma+\delta_j$。令 $t=\max(\sigma,z-L_y)$，由 (12) 得每个重块安全质量至少为 $B_*-t+\eta-b_*$。所以可取
$$
 D(t)=B_*-t+\eta-D_1,\qquad E(t)=B_*-t.
$$
条件 2 的单块要求恰等于此下界，两块要求由 $\eta\ge b_*$ 得出。

若 $z-L_y\le\sigma$，取 $t=\sigma,c=z$。此时 $D,E$ 固定，$f,c$ 随 $z$ 仿射变化。$z=\sigma$ 和 $z=z_{\max}$ 分别对应 `l0`、`l1small`。由凸性得 (17)。

若 $z-L_y\ge\sigma$，先仅考虑辅助不等式
$$
 \frac{C_1-P_*}{E(z)}+\frac{P_*}{z-aP}<D(z),\qquad P_*\in\{0,W_*\}. \tag{18}
$$
在 $z=\sigma$ 处由 `l0` 去掉非负费用得出，在 $z=z_{\max}$ 处恰为新的 `l1`。中间由凸性成立。实际 $t=z-L_y$，所以 $E(t)=E(z)+L_y$，$D(t)=D(z)+L_y$。普通行未屏蔽费用之和至多 $L_y$，在 (16) 中可取 $c=L_y+\theta$。因 $M_1\le1$，在 (18) 左方换用较大的 $E(t)$ 并加上实际费用至多增加 $M_1L_y\le L_y$，恰可由 $D$ 增量支付。这证明 (17)。辅助测试免去的费用在真实构造中已经补回。

### 指定点来自重块

此分支沿用 20000 版。自己的重块安全质量为 $z$。对其他块，上段的重块门槛推理只用 $F(y)<z$ 就给出下界 $B_*-z$，再由 (9) 得到下界 $z$。因此可取 $D=z-D_1,\ E=\max(z,B_*-z)$。点 $y\in Y$ 至多有一个轻支撑。

记 $\kappa=\texttt{cut},\ z_0=H_*-\kappa$。若某个特殊轻团的安全质量小于 $\kappa$，其接触量大于 $1-a-\kappa\ge\lambda$，因为 $z_0\ge B_*/2\ge\sigma>\lambda-\xi$。该行信用至少 $z_0$，所以 $z\ge z_0$，$E=z$，而普通行费用在 (16) 左方至多 $z-z_0$。第 4 节保证特殊团安全质量大于 $w$。取 $f=w$，先在 $z=z_0$ 用 `h4` 作零费用测试，再让 $z$ 增大。费用增量至多 $M_1(z-z_0)\le z-z_0$，分母 $E$ 不减，故 (17) 成立。

否则取 $f=\max(\kappa,H_*-z)$，$c=z$。安全量下界的第二项由特殊团接触量至多 $z+\xi$ 得到，达到门槛时用信用，未达到时用 $\lambda-\xi<\sigma$。若无特殊行，这个下界条件为空。由 (1)、(9) 及 $U\le(1-e)\texttt{plus}$ 得 $z\le1+\texttt{plus}$。在
$$
 \sigma,\qquad B_*/2,\qquad z_0,\qquad 1+\texttt{plus}
$$
四个依次非减的端点，分别用 `h0,h1,h2,h3`。相邻两端点间 $D,E,f,c$ 均仿射，重合端点直接使用端点式。综上任一亏费点都满足 $Z(y)<\sigma$。代码见 Tests（`project/lean/New617/Tests.lean`） 与 Single（`project/lean/New617/Single.lean`）。

## 9　改动四，双点按普通行是否有正费用分支

设 $x_1,x_2$ 是同一行中两个不接触的亏费点。要证明
$$
 F(x_1)+F(x_2)\ge\sigma . \tag{19}
$$
反设和小于 $\sigma$。指定这两点，舍去它们所在行，保留其余 $r-1$ 行。若原行是轻行，每点本已由这一行支撑，因支撑总数至多两个，所用轻行中至多一个支撑该点。若原行是重块，同样的唯一性来自第 4 节。各所用行均与指定点不交。

任意所用重块 $H_j$ 对任一点的接触量至多为 $\sigma+\delta_j$，否则该点仅此一笔信用就超过 $\sigma$。因此该块安全质量至少为
$$
 1-2\sigma-2e-\left(z_j+2s_j/h\right).
$$
设
$$
 D=1-2(\sigma+\gamma)+2\eta-D_2,\qquad E_{\max}=1-2\sigma-2e .
$$
对于一个或两个不同的所用重块，用 (12) 分别得到合计安全质量下界 $D+D_2-b_*$ 和 $D+E_{\max}+D_2-b_*$。所以条件 2 对任意 $0<E\le E_{\max}$ 均成立。这里 `tpos` 保证 $D>0$。

考虑任一所用特殊轻行 $i$。若它给这两点的信用合计至多为 $v$，则
$$
 c_{C_i}(x_1)+c_{C_i}(x_2)\le \max\{2\lambda,\ v+\xi+\lambda\}.
$$
确实，两点都未达到门槛时用 $2\lambda$。仅一点达到门槛时，该点接触量等于信用加 $\xi$，另一点至多 $\lambda$。两点都达到门槛时，和至多 $v+2\xi\le v+\xi+\lambda$。由 $u(C_i)\ge1-a$ 和并集界，特殊团的安全质量至少为
$$
 f(v)=\min\{1-a-2\lambda,\ 1-a-v-\xi-\lambda\}. \tag{20}
$$

**第一支，所有不支撑任一指定点的轻行均无正费用。** 这表示每一这样的行在两点的各笔信用均至多为 $\theta$。于是 (16) 左边为零，取 $c=\theta$。每一特殊行可取 $v=\sigma$，因 $\lambda-\xi<\sigma$ 有
$f=f(\sigma)=1-a-\sigma-\xi-\lambda$。用 `epos,elist,tlist` 选 $0<E_2\le\min(E_{\max},f)$。此时 (17) 只需
$$
 \frac{C_2}{E_2}+\frac{Dg}{f^2}<D . \tag{21}
$$
这就是 `tfinal`。

**第二支，存在正费用。** 取一个不支撑这两点中任一点的轻行 $i$，使其在某点的信用大于 $\theta$。它与任一特殊轻行 $j$ 不同。对 $p=1,2$ 均有
$c^*_{B_i}(x_p)+c^*_{B_j}(x_p)\le F(x_p)$。
相加即知 $j$ 对两点的合计信用小于 $\sigma-\theta$。所以在 (20) 中可取 $v=\sigma-\theta$。同时按一般界在 (16) 中取 $c=\sigma$。令
$$
 F_{\rm paid}=\lfloor f(\sigma-\theta)\rfloor_{12},\qquad
 E_{\rm paid}=\lfloor\min(E_{\max},F_{\rm paid})\rfloor_{12},
$$
其中下取整同样用 $10^{-12}$ 网格。`fpaid0,fpaid1,epaidp,epaid0,epaid1` 确保两者为正并满足所需上界。用 $f=F_{\rm paid},E=E_{\rm paid}$ 代入 (17)，只需
$$
 \frac{C_2}{E_{\rm paid}}+M_2(\sigma-\theta)+\frac{Dg}{F_{\rm paid}^2}<D . \tag{22}
$$
这就是 `tpaid`。两支均保留特殊团之间的完整冲突上界 $g/f^2$。产生正费用的普通行消耗了一部分信用，让特殊团留下更多候选，这正是 (22) 中可以提高安全质量下界的原因。两支用 (17) 均产生矛盾，遂得 (19)。见 Pair.creditCouple 与 pairCredit（`project/lean/New617/Pair.lean`）。

## 10　求和收尾与证书复核点

给每个亏费点赋权 $\omega(y)=F(y)/\sigma$，其他点赋权 $1$。任一行内缺边的两端权重之和至少为 1，因为若两端都亏费，可用 (19)。每个点又满足
$\omega(y)Z(y)\le F(y)$，对亏费点用第 8 节的 $Z(y)<\sigma$，其余点用定义。把各条无序缺边的两个端点分别计入，有
$$
 \sum_T W(T)/2\le\rho\sum_y\omega(y) Z(y)\le\rho\sum_y F(y).
$$
这与 (15) 直接冲突，因为 $\rho(1-\rho)>0$。多出的正项恰来自题设点数比 $r^2$ 多出的一个顶点。参见 Close（`project/lean/New617/Close.lean`） 和 FinishSum（`project/lean/Cutoff298/FinishSum.lean`）。

因此，只要上述有限比较成立，任意 $r\ge17000$ 的反例都将导致矛盾。由自然数良序性得统一阈值上界。Bound（`project/lean/Bound.lean`） 展示从任意无序边着色到编号顶点上递增对版本的对应，Result（`project/lean/Result.lean`） 给出允许任意对角线值的表述。

### 核对数值时应看什么

表内各有限小数表示精确有理数。按 README 生成工程后，在 project 目录执行 `python3 -IBS bin/check_tables.py 17000` 可独立复算秩调度、区间覆盖和端点比较。两行整数参数见第 2 节。以下摘出[算术记录](../raw/tables.log) 中几个可直接交叉核对的数值。

| 复核项 | 数值或位置 |
|---|---|
| 计划表、增长区间、负载配置数 | $28,\ 356,\ 1424$ |
| 最后一轮外部亏量上界 | $-1251509/50000000$ |
| 各计划表全部增长段的最小累计量 | $10024884537/10000000000>1$ |
| 单点最紧端点 | 第 1 表第 2 段 `h4`，比率 $5414306700009077188245000000000/5414574984075582225493921055449$ |
| 双点最紧端点 | 第 28 表第 6 段 `tpaid`，比率 $493329297342360819163246348616442444534918073/493382141187985277095148679763556400000000000$ |

单点比率指 (17) 的左方在两个费用端点取最大值后除以 $D$，双点比率取 (21)、(22) 各自左方除以 $D$。两者必须严格小于 1。参数定义中的弱不等式则允许取等。算术复核只涵盖有限比较，图论归约和相应 Lean 声明仍需独立审查。
