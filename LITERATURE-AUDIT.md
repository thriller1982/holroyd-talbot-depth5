# 深度 5 均匀蜘蛛树：文献查新与贡献边界

**检索日期：2026-12-08（UTC）。** 查新只涵盖截至检索时可访问、已索引的公开资料，不是对绝对首创或不存在未索引证明的保证。

## 结论与对象

在已核对的论文、预印本、引用索引与 Lean 公开仓库中，未找到先前完整覆盖以下任一命题的公开证明，亦未找到同范围的 Lean 4 形式化：

1. **均匀五边臂蜘蛛树。** 设 $T_m$ 有 $m\ge1$ 条五边长的臂，只有中心共用；任意 $1\le r\le m$，含某个指定叶的星族在相交的独立 $r$ 元集族中达到最大。这里 $\mu(T_m)=2m$，结论含临界 $r=m$，但不主张严格性、唯一性或更高秩。$m=1,2$ 分别是已知路径情形 $P_6,P_{11}$；$r=1$ 平凡。
2. **互不相交的 $mP_5$。** $P_j$ 表示 $j$ **顶点**路径，$mP_5=T_m-o$ 不含孤立点。其 $\mu=2m$（每个 $P_5$ 最少需要两个顶点的独立支配集），有同样的非严格区间 $1\le r\le m$。若全部原成员都省去中心，§2 的实体图压缩后只需估计 $w_0$，§4 直接给出指定端点星的最大性与 $[x^{r-1}]P_3(x)P_5(x)^{m-1}$ 的计数；这**不是**把蜘蛛树的双项上界直接当成森林上界。本文的 Lean 图论主定理以 $T_m$ 为对象；只有另有独立验收的森林签名时才宣称森林推论也单独通过机器验证。

约定：$\mu(G)$ 为极大（按包含）独立集的最小大小；$\alpha(G)$ 为独立集最大大小；“星心排序”只比较固定顶点星族，不比较一般相交族。

## 原文对照

| 来源 | 已有结果与本项目边界 |
|---|---|
| Holroyd–Talbot (2005), [Graphs with the Erdős–Ko–Rado property](https://arxiv.org/abs/math/0307073), [正式版 DOI](https://doi.org/10.1016/j.disc.2004.08.028) | 原始非严格猜想取 $r\le\mu(G)/2$，严格一侧为 $r<\mu(G)/2$；小秩、路径等文献边界不作为贡献。这里仅处理指定图族的非严格区间。 |
| Holroyd–Spencer–Talbot (2005), [Compression and Erdős–Ko–Rado graphs](https://doi.org/10.1016/j.disc.2004.08.041)；Borg–Holroyd (2009), [The Erdős–Ko–Rado properties of various graphs containing singletons](https://www.sciencedirect.com/science/article/pii/S0012365X0800472X) | 个别路径/路径幂已知；包括路径等分量的若干并定理需要孤立点，不能去掉这个假设来覆盖 $mP_5$。不能把“路径”或“一个路径与若干环的并”误读成任意多个非平凡路径的并。 |
| Feghali–Johnson–Thomas (2018), [Erdős–Ko–Rado theorems for a family of trees](https://arxiv.org/abs/1506.07741) | 已证均匀深度 2 爪及具有长为 1 臂的相关蜘蛛树情形；不包括均匀五边臂蜘蛛树的一般情形。 |
| Feghali–Hurlbert–Kamat (2020), [An Erdős–Ko–Rado theorem for unions of length 2 paths](https://arxiv.org/abs/1910.08849), [正式版 DOI](https://doi.org/10.1016/j.disc.2020.112121) | 长度按边数计：这里是 $mP_3$，不是 $mP_5$。其覆盖非严格 Holroyd–Talbot 区间 $r\le m/2$，而 $\mu(mP_3)=m$。该短路径结果不提供本项目两图族的全秩上界。 |
| Hurlbert–Kamat (2022), [On intersecting families of independent sets in trees](https://glennhurlbert.github.io/Papers/IFISTpub.pdf), [正式版 DOI](https://doi.org/10.1016/j.dam.2022.06.028) | Theorems 2.1–2.3 比较蜘蛛树各顶点星，并给出叶星的排序（$r\le\alpha$）。均匀蜘蛛树有叶对称性，所以任一叶已是星族之间的最大星心；不能据此推断任意相交族都不超过它。 |
| Frankl–Hurlbert (2024), [On the Holroyd–Talbot conjecture for sparse graphs](https://arxiv.org/html/2207.01661v3#S2), [DOI](https://doi.org/10.1016/j.disc.2023.113742) | Theorem 7 的蜘蛛树充分条件是 $r\le\sqrt{n\ln2}-(\ln2)/2$，此处 $n=5m+1$。以 $m=r=10$ 为例，右端约 $5.60$，未达临界秩。公式采用原文而非综述 Theorem 29 对减项的写法。 |
| Kupavskii, [Intersection theorems for uniform subfamilies of hereditary families, arXiv:2311.02246](https://arxiv.org/html/2311.02246) | Theorem 1 给一般遗传系统的较宽低秩区间（$t=1$ 时最小极大成员大小 $\ge C r\log^2(2r)$ 足够），原文明确说明改善部分有界度图和蜘蛛树结果。即便只代入其第一项充分条件 $n\ge 2^{13}r\log_2(2r)$，本项目两个图族在 $n=2m,r=m$ 都不满足。不能说此前所有结果都只到平方根秩。 |
| Fuentes–Kamat (2024 预印本), [On intersecting families of subgraphs of perfect matchings](https://arxiv.org/html/2407.12289#S2) | Theorems 2–3 分别证明混合型在 $n\ge2(p+s)$ 等条件下的 EKR（并处理边界与 $s=1$ 的部分尖锐结论）。这是配对端点分层与循环记数的直接先行文献。 |
| Nagy (2024 预印本), [An Erdős–Ko–Rado type theorem for subgraphs of perfect matchings](https://arxiv.org/html/2407.17455#S2) | Theorem 4 已对任取 $d$ 个整对、$s$ 个半对的所有层证明 $1\le2d+s\le n$ 时星族取得最大；比例为 $(2d+s)/(2n)$。它覆盖草稿使用的全部端点层，且不限于本图的权重支持层。草稿 §1 在该适用范围给出自含圆周证明；配对层不等式本身不是新结果。 |
| Hurlbert (2026), [A Survey of the Holroyd–Talbot Conjecture, arXiv:2501.16144v4](https://arxiv.org/html/2501.16144v4#S6) | Problem 1(d) 问所有蜘蛛树的 EKR 问题，并询问 $\ell$-均匀蜘蛛树与 $kP_{\ell+1}$ 之间的 EKR 等价性。本稿对前半给出深度 5 的特定答案。按综述的下标，深度 5 的等价性对象是 $mP_6$，**不是**本文直接删中心得到的 $mP_5$；本稿不宣称解决该等价性或一般蜘蛛树。 |
| Gunderson–Meagher–Morris–Pantangi (2025), [Hilton–Milner Theorem for the $r$-independent sets in a union of cliques](https://arxiv.org/html/2511.18785#S9) | §9 完整分析均匀深度 2 爪的 EKR 秩，重要但图类不同；删根为 $mK_2$ 而非 $mP_5$。 |
| 既有序列工作：[depth3](https://doi.org/10.5281/zenodo.24973987)、[depth4](https://doi.org/10.5281/zenodo.24979257)、[mixed-3-4](https://doi.org/10.5281/zenodo.24989041) | 分别处理均匀三边臂、均匀四边臂、三四边臂混合。它们不自动覆盖均匀五边臂；同名投影工具和端点层计数可复用，但主命题、根态与非根态的完成数不同。 |

## 可核查的检索与排除

- arXiv 与公开网页组合：Holroyd–Talbot / Erdős–Ko–Rado + five-edge arms / depth-five / depth 5 / uniform spiders / disjoint union of five-vertex paths / $P_5$ / linear forests，再用文献引用与版本入口复核。排除 [Hurlbert arXiv:2504.05406](https://arxiv.org/abs/2504.05406)（相交对象是路径本身，而非给定路径图的独立顶点集）、[arXiv:2601.16953](https://arxiv.org/abs/2601.16953)（完美多叉树星心排序）、[arXiv:2503.15608](https://arxiv.org/abs/2503.15608)（包括有孤立点的弦图；不能仅凭是森林就套用）。
- [OpenAlex 宽检索](https://api.openalex.org/works?search=Holroyd%20Talbot%20spider&per_page=25) 18 条，覆盖综述、稀疏上界、HK 星心、遗传系统上界以及若干不同主题结果；[深度五窄检索](https://api.openalex.org/works?search=Holroyd%20Talbot%20depth%20five%20uniform%20spider&per_page=10) 仅一条无关结果。路径并的宽查询有 95 条（核对首屏及相关前向引用），多数为其他路径/匹配问题；未发现完整覆盖，不把未逐篇读过的结果说成已排除。
- OpenAlex 以 2025-01-01 为起始日的前向引用：FHK 短路径并 [W3082874598](https://openalex.org/W3082874598) 三条，HK 星心 [W2542341248](https://openalex.org/W2542341248) 两条，稀疏蜘蛛 [W4387511575](https://openalex.org/W4387511575) 三条，综述 [W4406890361](https://openalex.org/W4406890361) 八条。检查到的相关后续主题包括弦图孤立点、配对、路径对象、广义 Hamming 图与完全图的笛卡尔积；均不提供这两个图族的全秩结论。
- [GitHub 匿名仓库检索](https://github.com/search?q=holroyd-talbot-depth5&type=repositories)：精确项目名为零；短语查询 “Holroyd-Talbot” Lean 只出现上述三个已发布同作者序列仓库；“uniform spiders” Lean 仅 depth3/4；“Erdos Ko Rado” “disjoint union” Lean 为零。另查网页索引中的 Lean 源码命名关键词。此方法不能排除未索引、不同命名、私有仓库或未发布工作。

## 建议论文定位

本稿的贡献应放在**由真实图上的独立集转向带权配对端点层**，并对任意相交族给出最大值，而不是重新发现“现有星族中最大的星心是叶”或端点圆形引理。对 $r>m/2$，两迹可能合起来占用所有臂；用 $2m$ 个端点标签中的共同缺席端点代替共同空臂，故 $r=m$ 仍适用。含根的 $w_1$ 用 $c_i\to a_i$ 压缩；不含根的 $w_0$ 借不交迹冲突图的互补端点模式做二分，取较重一侧并加入删点迹，利用严格权增排除冲突边。两条上界数同一片叶，精确总计为
\[
[x^{r-1}]P_3(x)P_5(x)^{m-1}
+
[x^{r-2}]P_2(x)P_4(x)^{m-1}
\]
（在公式中 $P_j(x)$ 为路径的独立集多项式；负次系数为零）。文件是查新与定位记录，不替代 Lean 公理审计和干净重编日志。

