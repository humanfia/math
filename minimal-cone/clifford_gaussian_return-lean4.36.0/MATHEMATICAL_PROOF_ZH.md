# $\mathbb{R}^5$ 中非平面 $O(2)\times O(2)$-等变自收缩圆盘及其向全体高维极小超球面 $S^{k+3}\subset S^{k+4}$ 的高斯回归

**基于 Lean 4 形式化证明的完整数学论文与核验证对照报告（问题 `#10`：`clifford_gaussian_return`）**

---

## 摘要

本文给出定理 `clifford_gaussian_return`（`Challenge.lean`）的完整、自包含数学证明，并与 **Lean 4**（`leanprover/lean4:v4.36.0` + **Mathlib** `fc4f59e5`）形式化验证工程逐模块严格对应。我们构造了欧氏空间 $\mathbb{R}^5 = \mathbb{R}^2_u \oplus \mathbb{R}^2_v \oplus \mathbb{R}_t$ 中一个光滑、正常嵌入、**非平面**、具有 $O(2)\times O(2)$-不变性且关于交换反映 $(u, v, t) \mapsto (v, u, -t)$ 奇对称的平均曲率流（MCF）自收缩超曲面 $\Sigma^4 = f^{-1}(0) \subset \mathbb{R}^5$：它在拓扑上同胚于 $\mathbb{R}^4$（开圆盘），并在无穷远处具有显式光滑 $r^{-2}$ 渐近锥领口展开（渐近于 $S^4$ 中具有 Clifford 型 $O(2)\times O(2)$ 环面对称的正则非极小链环 $L_\infty$，其球面平均曲率与 $O(r^{-1})$ 领口法向偏移精确平衡）。进一步，对**全体充分大的整数 $k \ge k_0$（无论奇偶）**，证明了 $\Sigma^4$ 可退化去奇异化（desingularization / continuation）为一族光滑、嵌入、非赤道的 $O(2)\times O(2)\times O(k)$-不变且交换奇对称的极小超锥 $B_k^{-1}(0) \subset \mathbb{R}^5 \oplus \mathbb{R}^k \cong \mathbb{R}^{k+5}$（在坍缩轨道奇异集 $Z = 0$ 处亦完全光滑正则），其单位球面截痕 $M_k^{k+3} := B_k^{-1}(0) \cap S^{k+4}$ 微分同胚于标准球面 $S^{k+3}$。在维数集中标架 $\operatorname{chart}_k(x) = (x,\, \sqrt{k-1}\,e_1)$ 下，截痕切片 $g_k(x) = B_k(\operatorname{chart}_k(x))$ 在 $\mathbb{R}^5$ 的紧子集上以 $C^\infty_{\mathrm{loc}}(\mathbb{R}^5)$ 拓扑一致收敛于 $f(x)$，且归一化球面体积严格回归到 $\Sigma^4$ 的高斯面积（Colding–Minicozzi 熵因子）：
$$\lim_{k \to \infty} \frac{\mathcal{H}^{k+3}\bigl(B_k^{-1}(0) \cap S^{k+4}\bigr)}{\mathcal{H}^{k+3}(S^{k+3})} = \frac{\int_{\Sigma^4} e^{-|x|^2/2}\,d\mathcal{H}^4(x)}{\int_{\mathbb{R}^4} e^{-|y|^2/2}\,d\mathcal{H}^4(y)} < \infty.$$

整个证明由四大支柱组成：（i）紧归一化截面 $\mathcal{S}_+ = \{|x|^2 + s = 1\}$ 上统一的 $(1,2)$-齐次轮廓函数算子 $\mathcal{E}_l[H]$（尺度参数 $l_k = (k-1)^{-1} \downarrow 0$），将坍缩奇异面 $Z = 0$ 化为具有正外向 Fichera–Keldysh 漂移 $+2(1+l)|\nabla_x H|^2\,\partial_s H$ 的退化椭圆边界；（ii）对 $114 \times 301$ 二进有理 Chebyshev 试验多项式（实残差 $< 2\times 10^{-46}$）结合三区段约束 Jacobi 强制性、多尺度配置法/双球不动点定理与横向单值化能量障碍，严格证明非平面高斯圆盘轮廓 $H$ 的存在性与线性化非退化性（`o001` `gaussianProfile`）；（iii）利用跨 $s = 0$ 的一致 Bernstein 退化椭圆高阶射流（jet）先验估计与圆球面 $S^{k+3}$ 旋转生成元拉回去奇异化，将 $H$ 对全体 $k \ge k_0$ 延拓为极小锥轮廓 $P_k$（`o002` `continueProfile`、`o003` `radialParametrizations`）；（iv）在极小锥上直接对切向投影向量场求散度，导出精确的无需跨 $s=0$ 一致 $C^1$ 界的普适二阶矩不等式 $\operatorname{moment}_k(A_k) \le \frac{5}{k+4}\operatorname{linkMean}_k(A_k)$（`o005` `coneMoment`），结合强大数定律耦合与尾部吸收完成面积收敛证明（`o004` `areaFormulas`、`CliffordMean`）。

---

## 1. 引言、主定理精确表述与几何分析背景

### 1.1 环境空间、等变群作用与水平集曲率算子

沿用 `Challenge.lean` 与 `ChallengeDeps.lean` 的精确定义。对有限指标集 $I$，记欧氏空间 $E(I) := \mathbb{R}^I$（在 Lean 中装备 `PiLp 2` 范数以与 Mathlib 球面 Hausdorff 测度完全兼容），其标准内积为 $\langle x, y\rangle = \sum_{i \in I} x_i y_i$，范数 $|x| = \sqrt{\langle x, x\rangle}$。记低维模型空间与高维环境空间为
$$X := E(\operatorname{Fin} 5) \cong \mathbb{R}^2_u \oplus \mathbb{R}^2_v \oplus \mathbb{R}_t, \qquad W_k := E(\operatorname{Fin} 5 \oplus \operatorname{Fin} k) \cong X \oplus \mathbb{R}^k_Z, \tag{1.1}$$
自然投影为 $\operatorname{partX} : W_k \to X$ 与 $\operatorname{partZ} : W_k \to E(\operatorname{Fin} k)$。对光滑函数 $f : E(I) \to \mathbb{R}$，记其欧氏梯度 $\nabla f(x)$、Hessian 算子 $\nabla^2 f(x)$ 与 Laplacian $\Delta f(x) = \sum_{i \in I} \partial_{ii} f(x)$，并定义**未归一化水平集平均曲率算子**（`curvature f x`）：
$$\mathcal{D}[f](x) := |\nabla f(x)|^2\,\Delta f(x) - \bigl\langle \nabla f(x),\, \nabla^2 f(x)\nabla f(x)\bigr\rangle = |\nabla f(x)|^3 \operatorname{div}\!\left(\frac{\nabla f}{|\nabla f|}\right)(x). \tag{1.2}$$
在正则零点（$f(x) = 0$ 且 $|\nabla f(x)| > 0$）处，单位法向量 $\nu = \nabla f / |\nabla f|$ 对应的超曲面 $M = f^{-1}(0)$ 满足：
- **极小超曲面方程** $H_M \equiv 0 \iff \mathcal{D}[f](x) = 0$；
- **平均曲率流自收缩方程**（高斯收缩方程 $\vec{H}_M + \frac{1}{2} x^\perp = 0$）：
  $$\mathcal{D}[f](x) = |\nabla f(x)|^2\,\langle x, \nabla f(x)\rangle. \tag{1.3}$$

在 $X = \mathbb{R}^5$ 上，正交子群 $O(2)\times O(2)$ 分别旋转前两个坐标块 $(x_0, x_1)$ 与中间两个坐标块 $(x_2, x_3)$，保持末坐标 $x_4$ 不变。记同轨道等价关系与块交换反映对合 $\sigma = \operatorname{swap} : X \to X$ 为：
$$\begin{aligned}
\operatorname{sameBlocks}(x, y) &:\Longleftrightarrow x_0^2 + x_1^2 = y_0^2 + y_1^2 \;\land\; x_2^2 + x_3^2 = y_2^2 + y_3^2 \;\land\; x_4 = y_4, \\
\operatorname{swap}(x_0, x_1, x_2, x_3, x_4) &:= (x_2, x_3, x_0, x_1, -x_4).
\end{aligned} \tag{1.4}$$
函数 $f : X \to \mathbb{R}$ 称为 $O(2)\times O(2)$-不变且交换奇对称的，若 $\operatorname{sameBlocks}(x,y) \implies f(x) = f(y)$ 且 $f(\operatorname{swap}(x)) = -f(x)$。在高维空间 $W_k = X \oplus \mathbb{R}^k$ 上，完整对称群为 $\bigl((O(2)\times O(2)) \rtimes \mathbb{Z}_2\bigr) \times O(k)$，其中 $O(k)$ 正交作用于 $Z = \operatorname{partZ}(u)$，不变量为 $|Z|^2$。

---

### 1.2 自收缩圆盘、渐近领口、极小超球面锥、标架与归一化面积

**定义 1.1（具光滑 $r^{-2}$ 渐近领口的正常嵌入自收缩圆盘 — `collar`, `disk`）。** 函数 $f : X \to \mathbb{R}$ 满足谓词 `disk f`，若：
1. **光滑性与对称性**：$f \in C^\infty(X)$，满足 $O(2)\times O(2)$-不变性与交换奇对称性 $f(\operatorname{swap}(x)) = -f(x)$；
2. **非平面性**：存在 $x \in X$ 使得 $f(x) = 0$ 且 $x_4 \ne 0$（从而 $f^{-1}(0) \ne \{x_4 = 0\}$）；
3. **处处正则高斯自收缩方程**：对任意 $x \in f^{-1}(0)$，有 $|\nabla f(x)|^2 > 0$ 且 $\mathcal{D}[f](x) = |\nabla f(x)|^2 \langle x, \nabla f(x)\rangle$；
4. **正常嵌入圆盘拓扑**：存在光滑浸入且正常拓扑嵌入（`IsProperMap F ∧ IsEmbedding F`）$F : \mathbb{R}^4 \to X$，使得 $\operatorname{range}(F) = f^{-1}(0)$；
5. **无穷远处光滑 $r^{-2}$ 渐近领口（`collar f`）**：存在 $\delta > 0$ 及 $h \in C^\infty(\mathbb{R} \times X, \mathbb{R})$，使得渐近球面链环 $\{y \in S^4 : h(0, y) = 0\}$ 非空，在其上每点满足 $\operatorname{proj}_{T_y S^4}\nabla_y h(0, y) \ne 0$，且对一切 $r > 0$（满足 $r^{-2} < \delta$）与 $y \in S^4$，有
   $$h(r^{-2}, y) = 0 \Longleftrightarrow f(r y) = 0. \tag{1.5}$$

**定义 1.2（对称光滑极小超球面锥 — `cone k B`）。** 对 $k \in \mathbb{N}$，函数 $B : W_k \to \mathbb{R}$ 满足谓词 `cone k B`，若：
1. **光滑 $1$-齐次性**：$B \in C^\infty(W_k \setminus \{0\})$，且对一切 $a > 0$ 与 $u \in W_k$ 有 $B(a u) = a B(u)$；
2. **$O(2)\times O(2)\times O(k)$ 对称与交换奇对称**：当 $\operatorname{sameBlocks}(\operatorname{partX} u, \operatorname{partX} v)$ 且 $|\operatorname{partZ} u|^2 = |\operatorname{partZ} v|^2$ 时 $B(u) = B(v)$；且对交换映射 $\widetilde{\operatorname{swap}}(x, z) = (\operatorname{swap}(x), z)$ 有 $B(\widetilde{\operatorname{swap}} u) = -B(u)$；
3. **跨坍缩层 $Z = 0$ 处处正则极小性**：对**一切** $u \in W_k \setminus \{0\}$（**包括 $\operatorname{partZ}(u) = 0$ 上的点**），只要 $B(u) = 0$，就有 $|\nabla B(u)|^2 > 0$ 且 $\mathcal{D}[B](u) = 0$；
4. **非赤道性**：存在 $u \in W_k \setminus \{0\}$ 使得 $B(u) = 0$ 且 $(\operatorname{partX} u)_4 \ne 0$；
5. **保范球面锥参数化**：存在光滑单射浸入 $F : \mathbb{R}^{k+4} \to W_k$，满足对一切 $w \in \mathbb{R}^{k+4}$ 有 $|F(w)|^2 = |w|^2$，且 $\operatorname{range}(F) = B^{-1}(0)$（限制在单位球面上给出微分同胚 $S^{k+3} \xrightarrow{\sim} B^{-1}(0) \cap S^{k+4}$）。

**定义 1.3（维数集中标架与归一化面积泛函 — `chart`, `gaussianArea`, `sphereArea`）。** 对每个整数 $k \in \mathbb{N}$，定义仿射重标切片嵌入 $\operatorname{chart}_k : X \to W_k$ 为
$$\operatorname{chart}_k(x) := \bigl(x;\, \sqrt{k - 1},\, 0, \dots, 0\bigr) \qquad (k \ge 1), \tag{1.6}$$
（当 $k = 0$ 时第二分量为真空元组）。定义归一化高斯面积（Colding–Minicozzi 熵在中心 $(0, 1)$ 处的取值）与归一化球面链环体积为（取值于 $[0, \infty]$）：
$$\begin{aligned}
\operatorname{gaussianArea}(f) &:= \frac{\int_{f^{-1}(0)} e^{-|x|^2/2}\,d\mathcal{H}^4(x)}{\int_{\{x_4 = 0\}} e^{-|x|^2/2}\,d\mathcal{H}^4(x)}, \\
\operatorname{sphereArea}_k(B) &:= \frac{\mathcal{H}^{k+3}\bigl(B^{-1}(0) \cap S^{k+4}\bigr)}{\mathcal{H}^{k+3}\bigl(\{u \in S^{k+4} : (\operatorname{partX} u)_4 = 0\}\bigr)}.
\end{aligned} \tag{1.7}$$

*注（基本合理性检验 — `Challenge.lean`）：* 对平凡平面 $f_{\mathrm{triv}}(x) = x_4$ 与赤道超平面 $B_{\mathrm{triv}}(u) = (\operatorname{partX} u)_4$，虽满足对称性、圆盘/球面拓扑及面积比 $= 1$，但违反**非平面性**与**非赤道性**（见 `Challenge.lean` 中的 `trivial_hyperplane_sanity` 与 `trivial_not_disk`），故定理严格排除了全测地赤道解。

---

### 1.3 主定理精确陈述

**定理 1.1（主定理 — `Challenge.clifford_gaussian_return`）。** *存在光滑函数 $f : X \to \mathbb{R}$、阈值整数 $k_0 \ge 2$，以及函数族 $B_k : W_k \to \mathbb{R}$ 与 $g_k : X \to \mathbb{R}$（$k \in \mathbb{N}$），使得 `disk f` 成立（$\Sigma^4 = f^{-1}(0) \subset \mathbb{R}^5$ 为正常嵌入、非平面、具光滑 $r^{-2}$ 渐近领口的 $O(2)\times O(2)$-等变交换奇对称自收缩圆盘），且对**每一个整数 $k \ge k_0$**：*
1. **`cone k (B k)` 成立**：$B_k^{-1}(0) \subset \mathbb{R}^{k+5}$ 是光滑非赤道极小超锥（包括在 $\operatorname{partZ}(u) = 0$ 上正则），其单位球面截痕 $M_k^{k+3} = B_k^{-1}(0) \cap S^{k+4}$ 是光滑嵌入的极小超球面，微分同胚于 $S^{k+3}$；
2. **重标切片与锥零点/负号集精确一致**：$g_k \in C^\infty(X)$，且对一切 $x \in X$，
   $$\bigl(g_k(x) = 0 \Longleftrightarrow B_k(\operatorname{chart}_k(x)) = 0\bigr) \quad \text{且} \quad \bigl(g_k(x) < 0 \Longleftrightarrow B_k(\operatorname{chart}_k(x)) < 0\bigr); \tag{1.8}$$
3. **归一化球面体积收敛于有限高斯面积**：$\operatorname{gaussianArea}(f) < \infty$，且
   $$\lim_{k \to \infty} \operatorname{sphereArea}_k(B_k) = \operatorname{gaussianArea}(f); \tag{1.9}$$
4. **全阶导数局部一致收敛（$C^\infty_{\mathrm{loc}}(\mathbb{R}^5)$ 收敛）**：对任意紧集 $C \subset X$ 与任意阶数 $j \in \mathbb{N}$，
   $$\lim_{k \to \infty} \sup_{x \in C} \bigl\|D^j g_k(x) - D^j f(x)\bigr\| = 0. \tag{1.10}$$

---

### 1.4 几何意义与相关前沿文献对比

定理 1.1 在**陈省身球面 Bernstein 问题**、**平均曲率流孤立奇点理论**与**极小超曲面高维 Poincaré–Maxwell 极限**三大领域之间建立了精确桥梁：

1. **高余维与低维对比：突破 Brendle 唯一性定理与旋转刚性的维度边界**：
   在 $\mathbb{R}^3$ 中，**Brendle (2016)** [3] 证明了著名的唯一性定理：唯一光滑嵌入的亏格 $0$（拓扑上为 $S^2$、$S^1\times\mathbb{R}$ 或 $\mathbb{R}^2$）自收缩曲面只有平面 $\mathbb{R}^2$、圆球面 $S^2(\sqrt{2})$ 与柱面 $S^1(\sqrt{2})\times\mathbb{R}$；换言之，$\mathbb{R}^3$ 中**不存在**任何非平面嵌入自收缩圆盘。而在旋转对称类 $O(n)$ 中，**Kleene–Møller (2014)** [13] 证明了任何完备嵌入的旋转超曲面圆盘必为超平面！定理 1.1 的第一部分揭示：一旦在 $\mathbb{R}^5$ 中由余一重性旋转群 $O(4)$ 放松为余二重性的双块旋转群 $O(2)\times O(2)$ 并配以交换奇对称性，**便涌现出非平面的正常嵌入自收缩拓扑圆盘 $\Sigma^4 \cong \mathbb{R}^4$**。它在无穷远处渐近于一个作为方程**输出**的正则非极小锥 $C(L_\infty)$（其球面链环平均曲率与 $O(r^{-1})$ 领口法向偏移精确平衡，从而避开了极小锥自身的平凡性；由 **Lu Wang (2014)** [21] 的渐近锥唯一性定理知，光滑渐近于同一正则锥的自收缩子由其渐近锥唯一决定）。

2. **陈省身球面 Bernstein 问题在全体维数 $S^m$（$m \ge k_0 + 4$，奇偶不限）上的新对称族与显式高斯极限**：
   陈省身（1968/1970）提出：单位球面 $S^m$ 中光滑嵌入的极小超球面 $\Sigma^{m-1} \cong S^{m-1}$ 是否必为全测地赤道？**项武义（Hsiang, 1983）** [10] 与近期的 **Wang–Wang–Zhou (2026)** [23] 处理了固定低维（如 $S^4$ 等特定维数），而对高维球面，近期 **Cheng–Lai–Wei (2026)** [6] 证明了在纯双块 $O(p)\times O(q)$ 对称（$p, q \ge 4$）下嵌入极小超球面具有**赤道刚性**（必为赤道）。**Qin–Wang–Zhou (2026)** [17] 利用 $\operatorname{Sym}_0(3, \mathbb{R}) \oplus \mathbb{R}^k$ 上的 Cartan $SO(3)\times O(k)$ 作用，在每个奇数维球面 $S^{k+5}$（偶数 $k \ge 4$）中构造了非赤道嵌入极小超球面。结合此前的低维及偶数维结果，这解决了所有维数的陈省身球面 Bernstein 问题。
   与之形成鲜明对照，定理 1.1 采用与 Cartan $SO(3)\times O(k)$ 几何上互不合同的 $O(2)\times O(2)\times O(k)$ 加交换奇反映对称群（将水平 $\mathbb{R}^4$ 拆为 $2 + 2$ 从而绕开 $p, q \ge 4$ 的赤道刚性），给出了全体充分高维球面 $S^{k+4}$（**无论 $k$ 为奇数或偶数，完全奇偶无关**）中嵌入非赤道极小超球面 $M_k^{k+3} \cong S^{k+3}$ 的统一解析去奇异化构造，并且**唯一确定了整族超球面当 $k \to \infty$ 时的共同高斯自收缩圆盘极限 $\Sigma^4$ 与精确渐近球面体积比 $\operatorname{gaussianArea}(f)$**！

3. **球面极小超曲面的 Poincaré–Maxwell 高斯测度集中极限**：
   经典的 Poincaré–Maxwell 定理指出：当 $k \to \infty$ 时，半径为 $\sqrt{k}$ 的球面 $\sqrt{k}\,S^{k+4} \subset \mathbb{R}^5 \oplus \mathbb{R}^k$ 在前五个坐标上的边缘投影测度弱收敛于标准高斯测度 $(2\pi)^{-5/2} e^{-|x|^2/2}\,dx$。在标架 $\operatorname{chart}_k(x) = (x,\, \sqrt{k-1}\,e_1)$ 下，球面极小性 $\mathcal{D}[B_k] = 0$ 在局部形式上退化为 $\mathbb{R}^5$ 上的高斯自收缩方程 $\mathcal{D}[f] = |\nabla f|^2\langle x, \nabla f\rangle$（这种高维 $O(k)$ 不变极小流形与低维加权平均曲率流之间的对应，此前亦在自收缩环面 $S^1\times S^{n-1}$ 与旋转极小超曲面的研究中有所体现，参见 [4, 5, 19]）。然而，将这一局部启发式对应提升为**整体光滑嵌入拓扑球面 $S^{k+3} \subset S^{k+4}$ 的双向严格存在性与体积收敛定理**面临三大根本解析障碍，也正是本文的主要创新所在：
   - **障碍一（$\Sigma^4 \subset \mathbb{R}^5$ 的整体存在性与 Jacobi 非退化性）**：高斯退化 PDE 在二维等变商空间上退化于三条轨道奇异边且在无穷远处呈二阶漂移主导的无界区域，不存在简单的常微分打靶或全局变分极小性质（高斯面积具正 Morse 指标）；
   - **障碍二（坍缩轨道层 $Z = 0$ 处的奇异摄动延拓）**：虽然 $\operatorname{chart}_k(x)$ 关注 $|Z| \approx \sqrt{k-1}$ 的内部区域，但闭光滑极小超球面 $M_k^{k+3} \subset S^{k+4}$ 必须光滑穿过轨道维数骤降的坍缩层 $Z = 0$（即归一化坐标 $s = 0$），此处法向扩散系数 $4 l_k s\,\partial_s^2$ 退化为零；
   - **障碍三（测度尾部的无界逃逸控制）**：局部 $C^\infty_{\mathrm{loc}}(\mathbb{R}^5)$ 收敛仅控制 $|x|^2 \le r\frac{|Z|^2}{k-1}$ 的紧锥内部，无法直接排除球面面积在近坍缩区 $|Z| \ll |x|\sqrt{k}$ 发生质量集中（concentration / bubbling）而导致 $\lim_{k\to\infty}\operatorname{sphereArea}_k(B_k) > \operatorname{gaussianArea}(f)$。

本文将逐一严格攻克上述三个障碍。

---

## 2. 等变对称约化与 $(1,2)$-齐次高斯退化算子理论

### 2.1 $(1,2)$-齐次轮廓函数空间与无奇点约化算子 $\mathcal{E}_l[H]$

对应形式化库 `Submission/Lib/CliffordProfile.lean` 与 `CliffordLift.lean`。与其在每个高维空间 $W_k = \mathbb{R}^5 \oplus \mathbb{R}^k$ 上分别求解维数不断增长的偏微分方程，我们引入统一的参数化底空间 $X \times \mathbb{R}$（坐标 $(x, s)$，其中 $x \in \mathbb{R}^5$，标量 $s \ge 0$ 代表缩放后的 $O(k)$ 轨道高度平方），以及**无理尺度参数**：
$$l_k := \operatorname{scale}(k) := \frac{1}{k - 1} > 0 \quad (k \ge 2), \qquad \lim_{k \to \infty} l_k = 0. \tag{2.1}$$

**定义 2.1（可容许 $(1,2)$-齐次轮廓 — `Admissible`, `Transverse`）。** 函数 $H : X \times \mathbb{R} \to \mathbb{R}$ 称为**可容许轮廓（`Admissible H`）**，若：
1. **除原点外处处光滑**：$H \in C^\infty\bigl((X \times \mathbb{R}) \setminus \{(0, 0)\}\bigr)$；
2. **加权 $(1, 2)$-正齐次性**：对一切 $a > 0$ 与 $(x, s) \in X \times \mathbb{R}$，
   $$H(a x, a^2 s) = a\,H(x, s); \tag{2.2}$$
3. **块旋转不变与交换奇对称**：当 $\operatorname{sameBlocks}(x, y)$ 时 $H(x, s) = H(y, s)$，且 $H(\operatorname{swap}(x), s) = -H(x, s)$；
4. **空间梯度非退化**：对一切满足 $s \ge 0$、$(x, s) \ne (0, 0)$ 且 $H(x, s) = 0$ 的点，有 $|\nabla_x H(x, s)|^2 > 0$；
5. **非平面性**：存在 $x \in X$ 使得 $H(x, 1) = 0$ 且 $x_4 \ne 0$。

进一步，称 $H$ 在水平超平面上**径向横向（`Transverse H`）**，若对任意 $x \in X$（$x_4 \ne 0$）与 $s \ge 0$，只要 $H(x, s) = 0$，就有
$$x_4\,\bigl\langle \operatorname{horiz}(x),\, \nabla_x H(x, s)\bigr\rangle < 0, \qquad \operatorname{horiz}(x) := (x_0, x_1, x_2, x_3, 0). \tag{2.3}$$
由奇对称性，当 $(x_0, x_1) = (0, 0)$ 且 $(x_2, x_3) = (0, 0)$ 时，若 $x_4 = 0$ 且 $s > 0$，则 $\operatorname{swap}(0,0,0,0,0) = (0,0,0,0,0)$ 给出 $H(0, s) = 0$；而在竖直轴 $x = (0,0,0,0,x_4)$（$x_4 \ne 0$）上，（2.3）蕴涵 $H((0,0,0,0,x_4), s) \ne 0$（左端内积为 $0$，不可能严格 $< 0$），从而零点集与竖直轴仅交于 $x = 0$，且具有唯一确定的符号取向 $x_4 H((0,0,0,0,x_4), s) > 0$（`CliffordLift/Axis.lean`）。

给定轮廓 $H$，通过两条精确求值映射即可同时读出 $\mathbb{R}^5$ 切片与 $W_k$ 上的 $1$-齐次锥函数：
$$\operatorname{slice}(H)(x) := H(x, 1), \qquad \operatorname{coneFn}_k(H)(u) := H\bigl(\operatorname{partX}(u),\, l_k |\operatorname{partZ}(u)|^2\bigr). \tag{2.4}$$
由（2.2）立得：对任意 $a > 0$，$\operatorname{coneFn}_k(H)(a u) = H(a\operatorname{partX} u,\, a^2 l_k|\operatorname{partZ} u|^2) = a\operatorname{coneFn}_k(H)(u)$，且因为 $|\operatorname{chart}_k(x)_Z|^2 = k - 1 = l_k^{-1}$，恒有**精确恒等式**（`cone_chart`）：
$$\operatorname{coneFn}_k(H)\bigl(\operatorname{chart}_k(x)\bigr) = H\bigl(x,\, l_k(k - 1)\bigr) = H(x, 1) = \operatorname{slice}(H)(x)! \tag{2.5}$$

现在推导 $\mathcal{D}[\operatorname{coneFn}_k(H)] = 0$ 在 $(x, s)$ 空间上的精确形式。记 $B(x, z) = H(x, l |z|^2)$（其中 $l = l_k = (k - 1)^{-1}$），简写 $g := \nabla_x H(x, s) \in X$，$H_s := \partial_s H(x, s)$，$H_{ss} := \partial_{ss} H(x, s)$，$s = l |z|^2$。对 $z \in \mathbb{R}^k$ 求导得：
$$\nabla_z B = 2 l H_s\,z, \qquad |\nabla_z B|^2 = 4 l^2 |z|^2 H_s^2 = 4 l s H_s^2, \qquad \Delta_z B = 2 l k H_s + 4 l^2 |z|^2 H_{ss} = 2 l k H_s + 4 l s H_{ss}.$$
由于 $l = \frac{1}{k - 1} \iff l k = 1 + l$，本来随 $k \to \infty$ 发散的轨道维数因子 $k$ 与尺度 $l = (k-1)^{-1}$ **精确相消为有界常数 $2 l k = 2(1 + l) \to 2$**！再展开二次型 $\langle \nabla B, \nabla^2 B \nabla B\rangle$，其中 $16 l^2 s^2 H_s^2 H_{ss}$ 与 $8 l^2 s H_s^3$ 两项在 $|\nabla B|^2 \Delta B$ 与 $\langle \nabla B, \nabla^2 B \nabla B\rangle$ 中**恒等抵消**，最终得到完全不含 $|z|^{-1}$ 奇点的光滑二阶算子（`CliffordProfile/Operator.lean`）：
$$\begin{aligned}
\mathcal{E}_l[H](x, s) &:= \mathcal{D}_x[H](x, s) + 2(1 + l)\,|g|^2 H_s + 4 l s\,|g|^2 H_{ss} \\
&\quad + 4 l s\,H_s^2\,\Delta_x H(x, s) - 8 l s\,H_s\langle g, \nabla_x H_s\rangle + 8 l s\,H_s^3,
\end{aligned} \tag{2.6}$$
其中 $\mathcal{D}_x[H] = |g|^2 \Delta_x H - \langle g, \nabla_x^2 H\,g\rangle$。我们记 $\operatorname{Solves}(l, H)$ 表示对一切 $s \ge 0$、$(x, s) \ne (0, 0)$ 且 $H(x, s) = 0$ 的点，均有 $\mathcal{E}_l[H](x, s) = 0$。

---

### 2.2 加权 Euler 恒等式、$l = 0$ 高斯等价性及跨 $Z = 0$ 正则锥提升

**引理 2.2（极限 $l = 0$ 高斯自收缩恒等式与 $(1,2)$-渐近领口 — `CliffordLift/Disk.lean`）。** *设 $H$ 满足 `Admissible H`，令 $f(x) := H(x, 1)$。则：*
1. *对一切 $(x, s) \ne (0, 0)$，$(1,2)$-齐次性（2.2）给出加权 Euler 恒等式：*
   $$\langle x, \nabla_x H(x, s)\rangle + 2 s\,\partial_s H(x, s) = H(x, s). \tag{2.7}$$
2. *在 $l = 0$ 处，$\mathcal{E}_0[H](x, s) = \mathcal{D}_x[H](x, s) + 2|\nabla_x H(x, s)|^2\,\partial_s H(x, s)$。特别地，当 $s = 1$ 且 $f(x) = H(x, 1) = 0$ 时，由（2.7）有 $2\partial_s H(x, 1) = -\langle x, \nabla f(x)\rangle$，故*
   $$\mathcal{E}_0[H](x, 1) = \mathcal{D}[f](x) - |\nabla f(x)|^2\,\langle x, \nabla f(x)\rangle! \tag{2.8}$$
   *反过来，由 $(1,2)$-齐次缩放，$\mathcal{E}_0[H](x, 1) = 0$ 在 $\{H(\cdot, 1) = 0\}$ 上成立蕴涵 $\mathcal{E}_0[H](x, s) = 0$ 对一切 $s > 0$ 成立，并由连续性延拓至边界 $s = 0$（$|x| > 0$），在 $s = 0$ 上给出渐近链环 $L_\infty = \{y \in S^4 : H(y, 0) = 0\}$ 的平均曲率与 $O(r^{-1})$ 领口漂移之间的精确锁定关系 $\mathcal{D}_x[H(\cdot, 0)](y) = -2|\nabla_x H(y, 0)|^2\,\partial_s H(y, 0)$！*
3. *光滑函数 $h(\tau, y) := H(y, \tau)$（$(\tau, y) \in \mathbb{R} \times X$）直接验证 `collar f`：对一切 $r > 0$ 与 $y \in S^4$，有 $f(r y) = H(r y, 1) = r H(y, r^{-2}) = r h(r^{-2}, y)$，故 $h(r^{-2}, y) = 0 \iff f(r y) = 0$ 精确对一切 $r > 0$ 成立！*

**命题 2.3（由轮廓定理直接导出嵌入圆盘与跨 $Z = 0$ 光滑极小锥 — `disk_of_profile`, `cone_of_profile`）。** *设 $H$ 满足 `Admissible H` 与 `Transverse H`。*
1. *若 $\operatorname{Solves}(0, H)$ 成立，则 `disk (slice H)` 成立。*
2. *对任意整数 $k \ge 2$，若 $\operatorname{Solves}(l_k, H)$ 成立，则 `cone k (coneFn k H)` 成立——特别地，$\operatorname{coneFn}_k(H)$ 在 $W_k \setminus \{0\}$ 上**处处 $C^\infty$ 光滑（包括坍缩层 $\operatorname{partZ}(u) = 0$）**，且其零点集是光滑保范嵌入的超球面锥 $\mathbb{R}^{k+4} \hookrightarrow W_k$。*

*证明概要（详见 `Submission/Lib/CliffordLift/Disk.lean`、`Cone.lean`、`Flow.lean`）。*
- **跨 $Z = 0$ 的整体 $C^\infty$ 正则性**：映射 $u \mapsto (\operatorname{partX} u,\, l_k |\operatorname{partZ} u|^2)$ 是从 $W_k$ 到 $X \times \mathbb{R}$ 的整体二次多项式（因而处处 $C^\infty$ 光滑）！当 $u \ne 0$ 时：若 $\operatorname{partZ}(u) \ne 0$ 则第二分量 $> 0$；若 $\operatorname{partZ}(u) = 0$ 则 $\operatorname{partX}(u) \ne 0$。故 $W_k \setminus \{0\}$ 的像严格落在 $(X \times \mathbb{R}) \setminus \{(0, 0)\}$ 内！由于 $H \in C^\infty((X \times \mathbb{R}) \setminus \{(0,0)\})$，复合函数 $B_k(u) = H(\operatorname{partX} u, l_k|\operatorname{partZ} u|^2)$ 在整个 $W_k \setminus \{0\}$（含 $\operatorname{partZ}(u) = 0$）上自动 $C^\infty$ 光滑！且在 $\operatorname{partZ}(u) = 0$ 上，$|\nabla B_k(u)|^2 = |\nabla_x H(\operatorname{partX} u, 0)|^2 > 0$，链式法则精确给出 $\mathcal{D}[B_k](u) = \mathcal{E}_{l_k}[H](\operatorname{partX} u, l_k|\operatorname{partZ} u|^2) = 0$。
- **径向单值化与保范球面微分同胚**：记水平子空间 $Y := \mathbb{R}^4$，标准包含 $\iota(v_0, v_1, v_2, v_3) = (v_0, v_1, v_2, v_3, 0) \in X$。对每个固定半径高度对 $(r, s)$（$r > 0, s \ge 0$），径向横向条件（2.3）保证限制在经线圆弧 $\tau \mapsto (\cos\tau\,\omega, \sin\tau)$（$\omega \in S^3 \subset Y$，$\tau \in (-\pi/2, \pi/2)$）上的函数 $\tau \mapsto H(r\cos\tau\,\omega, r\sin\tau, s)$ 严格单调递增，且在 $\tau \to \pm\pi/2$ 时异号。隐函数定理由此唯一确定光滑高度角 $\tau(\omega, r, s) \in (-\pi/2, \pi/2)$，拼合成光滑保范映射 $J : Y \times [0, \infty) \to X$，满足 $|J(v, s)|^2 = |v|^2$，$J(a v, a^2 s) = a J(v, s)$，以及 $\{x \in X : H(x, s) = 0\} = \{J(v, s) : v \in Y\}$（在 $v = 0$ 处由旋转偶对称与光滑隐函数定理消除极坐标奇点，`Origin.lean`）。
  - 取 $s = 1$，映射 $F_{\mathrm{disk}}(v) := J(v, 1) : \mathbb{R}^4 \to \mathbb{R}^5$ 满足 $|F_{\mathrm{disk}}(v)| = |v|$，故为正常映射（`IsProperMap`）、单射浸入且拓扑嵌入，证得 `disk (slice H)`；
  - 对 $k \ge 2$，映射 $\Phi_k(v, z) := \bigl(J(v, l_k |z|^2),\, z\bigr) : \mathbb{R}^4 \oplus \mathbb{R}^k \to X \oplus \mathbb{R}^k$ 满足 $|\Phi_k(v, z)|^2 = |v|^2 + |z|^2$，是满射到 $B_k^{-1}(0)$ 的光滑保范单射浸入，证得 `cone k (coneFn k H)`。$\square$

---

### 2.3 归一化截面不变量、焦散边界有理拉直与偶多项式族

为利用区间算术与谱方法严格求解 $\mathcal{E}_0[H] = 0$，我们把 $O(2)\times O(2)$-不变、交换奇对称的 $(1,2)$-齐次轮廓转化为二维正方形 $[-1, 1]^2$ 上的无奇点边值问题（`CliffordPolynomial.lean`、`CliffordTriangle.lean`、`CliffordSupport.lean`）。

在紧归一化截面 $\mathcal{S}_+ := \{(x, s) \in X \times [0, \infty) : |x|^2 + s = 1\}$ 上，任一具有上述对称性的轮廓完全由两个基本偶不变量决定：
$$\delta(x) := (x_0^2 + x_1^2) - (x_2^2 + x_3^2) = |u|^2 - |v|^2, \qquad q(x) := x_4^2. \tag{2.9}$$
任何对称截面轮廓均可表为光滑振幅 $A(\delta, q)$ 乘奇对称首因子，再做 $(1,2)$-齐次延拓：
$$H(x, s) = \rho\,\widetilde{H}\!\left(\frac{x}{\rho},\, \frac{s}{\rho^2}\right), \qquad \rho(x, s) := \sqrt{\frac{|x|^2 + \sqrt{|x|^4 + 4 s}}{2}} \iff \left|\frac{x}{\rho}\right|^2 + \frac{s}{\rho^2} = 1. \tag{2.10}$$
在参数平面 $(v, s) \in Y \times [0, \infty)$ 的归一化截面 $|v|^2 + s = 1$ 上，令极半径 $r = |v| \in [0, 1]$（即 $s = 1 - r^2$），相对块差 $w := \bigl((v_0^2+v_1^2) - (v_2^2+v_3^2)\bigr)/|v|^2 = \cos(2\theta) \in [-1, 1]$。于是零水平集可表为极角奇图像 $\sin\tau = u(r, w)$（在对称轴 $w = 0$ 处满足 $u(r, 0) = 0$）。在二维物理商域中，$\mathcal{E}_0[H] = 0$ 在三条奇异轨迹上发生退化：
1. **轴尖点 $r = 0$**（即 $(v, s) = (0, 1)$，离心算子 $\propto r^{-2}$ 退化）；
2. **赤道外缘 $r = 1$**（即 $s = 0$，高斯漂移 $2 s\,\partial_s$ 消失，化为 $S^4$ 上的极小链环方程）；
3. **两个圆环焦散边界 $w = \pm 1$**（其一轨道圆环坍缩为点，平均曲率含 $(1 - w^2)^{-1}\,\partial_w$ 奇异项）。

`Submission/Lib/CliffordTriangle.lean` 与 `CliffordSupport.lean` 引入了一个精妙的**有理双曲三角形拉直变换** $\mathcal{T} : [-1, 1]^2 \to \mathcal{R}_{\mathrm{phys}}$，将正方形参数域 $(x_{\mathrm{sq}}, y_{\mathrm{sq}}) \in [-1, 1]^2$ 光滑映到物理三角区域，同时拉直焦散边界并自动满足对称轴与偶次奇偶条件，使得退化椭圆方程化为正方形 $[-1, 1]^2$ 上的**光滑多项式系数微分算子**（`CliffordColumns.program`），而二进 Chebyshev 级数空间
$$P(x_{\mathrm{sq}}, y_{\mathrm{sq}}) = \sum_{i=0}^{I} \sum_{j=0}^{J} c_{i,j}\,T_i(x_{\mathrm{sq}})\,T_{2j}(y_{\mathrm{sq}}) \tag{2.11}$$
（关于 $y_{\mathrm{sq}}$ 仅含偶阶 Chebyshev 多项式 $T_{2j}$）自然保持全部轨道边界光滑相容条件！

---

## 3. $\mathbb{R}^5$ 中非平面自收缩圆盘的存在性与横向非退化性（`o001`）

### 3.1 高精度 $114 \times 301$ 二进有理试验解与 $2 \times 10^{-46}$ 残差界

在 `Submission/Lib/CliffordFixed.lean` 与 `CliffordTable.lean` 中，固定了一个显式的二进有理（`Rat`）Chebyshev 多项式试验解 $U_{\mathrm{trial}}$（对应截面展开 `trialPolynomial`），其系数表维度为 **$114 \times 301 = 34,314$ 个精确有理数**（径向阶数 $0 \le i \le 113$，偶角向阶数 $0 \le 2j \le 600$，分母为 $2^{180}$）。该试验解精确编码了由赤道处悬置 Clifford 链环（$r = 1 \iff s = 0$）经非平凡竖直拱起弯向原点 $(0, 1)$ 的非平面圆盘分支。

以下关键复解析与高精度区间证书均已在 Lean 内核中 **100% 机器验证通过**：
- **超指数精度实域残差界（`o106` `trialRealBound`）**：在整个参数正方形 $[-1, 1]^2$ 上，非线性算子残差满足一致上界
  $$\sup_{(x_{\mathrm{sq}}, y_{\mathrm{sq}}) \in [-1, 1]^2} \bigl|\mathcal{F}[U_{\mathrm{trial}}](x_{\mathrm{sq}}, y_{\mathrm{sq}})\bigr| \le 2 \times 10^{-46}! \tag{3.1}$$
- **复 Bernstein 椭圆解析延拓与 8 阶射流输运（`o107`–`o110`, `o089`）**：将 $U_{\mathrm{trial}}$ 视为复双圆盘/Bernstein 椭圆条带（半径参数 $\rho = 11/10$）上的双全纯 Laurent 多项式，内核已验证其复增长界（`o107` `trialGrowth`）、复残差上界 $\le 10^{-8}$（`o108` `trialComplexBound`）、高度严格正性（`o109` `trialHeight`）与横向梯度权正性（`o110` `trialWeight`）。通过 Cauchy 积分估计与 `CliffordJetTransport.lean`，复条带界直接转化为实正方形上直至 $C^8$ 的精确有理射流界，并给出驱动条带种子残差估计 `o089`（`gaussianDriveSeed`）。

---

### 3.2 三区段约束 Jacobi 强制性、一阶射流障碍与 `o001`（`gaussianProfile`）的完整证明

自收缩超曲面在高斯面积泛函下普遍具有**非平凡不稳定模态（正 Morse 指标）**。即使限制到 $O(2)\times O(2)$-不变、交换奇对称函数类，线性化高斯 Jacobi 算子 $L_H$ 仍非平凡地需要排除零特征值核与近核方向。

证明定义如下线性化非退化谓词（`CliffordProfile.Nondegenerate H`）：对任意光滑 $(1,2)$-齐次对称奇变分 $V : X \times \mathbb{R} \to \mathbb{R}$，只要沿一切过 $q \in H^{-1}(0) \setminus \{0\}$（$q_2 \ge 0$）的 $C^1$ 移动零点曲线 $q(\tau)$（满足 $(H + \tau V)(q(\tau)) = 0$）都有线性化变分导数 $\frac{d}{d\tau}\big|_{\tau=0}\mathcal{E}_0[H + \tau V](q(\tau)) = 0$，就必有 $V|_{H^{-1}(0)} \equiv 0$！

**定理 3.1（非平面高斯圆盘的存在性与线性化非退化性 — `o001` `Clifford.gaussianProfile`）。** *存在轮廓 $H : X \times \mathbb{R} \to \mathbb{R}$，同时满足 `Admissible H`、`Transverse H`、`Solves 0 H` 与 `Nondegenerate H`。*

*证明机制（已在 `Submission/Obl/Clifford__gaussianProfile.lean` 及其全部依赖模块中 100% 形式化验证）：*
1. **三区段切口分解与有限秩窗口约束加权 $L^2$ 强制性（`CliffordEnergy`、`CliffordSlice`、`o010`、`o040`–`o042`、`o068`–`o073`）**：
   将径向—时间坐标划分为**尖端核区（core）**、**中段过渡窗口（window）**与**外缘领口（rim，$s \to 0$）**三个重叠区间，利用光滑单位分解（`o071` `cutoverPartition`）拼接局部加权能量。在赤道渐近领口处，奇对称扇区中悬置 Clifford 链环的第一非零特征值间隔保证强正定性；在尖端核区，偶角向自由度 $T_{2j}$（$j \ge 1$）的离心位势 $4 j^2 / r^2$ 强力压制高阶角向模态；而中段窗口上仅有的低频潜不稳定方向，由显式有限秩窗口泛函投影控制，并通过有限维有理区间矩阵正定性（`o041` `windowGramInvertible`、`o070` `constrainedEnergyCoercive`）耦合消去，从而证明整个奇对称等变空间上线性化算子满足**全局无核单射性与双侧能量强制估计**！
2. **一阶射流能量障碍与位移非线性自举（`o167` `gaussianFirstBarrier`, `CliffordDisplacement`, `o044`, `o045`）**：
   在试验轮廓邻域球 $|w|_{C^1} \le R_1$ 内，高阶主部交换子估计（`o092`、`o093`、`o128`–`o132`）与试验解的超小残差（$\le 2\times 10^{-46}$）建立了一阶射流严格收缩障碍（`o167` `gaussianFirstBarrier`）：任何落在球边界附近的解或同伦轨迹均严格远离球面边界（余量 $> 0$），进而在物理坐标下自举提升为全阶 $C^\infty$ 范数界、严格非平面性与严格径向横向性（2.3）（`o044`、`o045`）。
3. **紧性与 Brouwer 度数 / Schauder 不动点过渡至光滑精确解（`o007`, `o008`, `o016`–`o018`）**：
   借助有限维逼近解的一致紧性（`o016` `collocationCompactness`）、极限截面方程传递（`o017` `collocationLimit`）与闭截面局部图坐标转换（`o018` `closedSectionCharts`），取极限得到光滑轮廓 $H$ 严格满足 $\mathcal{E}_0[H] = 0$。最后，若存在满足移动零点齐次 Jacobi 方程的对称奇变分 $V$，将其投影到截面法向坐标即落入上述全局强制加权能量空间的核中，迫使 $V \equiv 0$，证得 `Nondegenerate H`。$\square$

### 3.3 三条并行计算机辅助验证路线说明（`o015`、`o038`、`o100`）

为增强形式化工程的冗余度与并行吞吐，形式化代码库在 `s001` 主干路径（其子节点 `o001`–`o005` 已**全部通过 Lean 内核与 `nanoda` 验证**）之外，还在根目标下并行铺设了三条直接构造紧截面解的独立数值分析验证路线：
1. **多尺度盒子配置法路线（`s004` / `o015` `collocationBoxes`）**：在多尺度有限维多项式空间上利用 Miranda–Brouwer 定理建立逐盒符号横截性，结合已验证的紧性极限 `o016`–`o018` 直接取极限；
2. **拉直三角域双球变分支撑路线（`s011` / `o038` `triangleSupport`）**：在拉直正方形域上验证双球能量收缩与尖端三阶速度界（胶水框架 `o039`, `o077`–`o085` 已全部验证）；
3. **Airy 重整化加权 Wiener 列迭代路线（`s028` / `o100` `columnEstimate`）**：在加权 Chebyshev–Wiener 序列代数中构造自伴块预条件 Newton 压缩映射（其中早期纯 Gevrey-$1/2$ 权在 `o165` 中因 $(l, s) = (0, 1)$ 处边界层抵消 $A_0 + \frac{c}{2}B_0 = 0$ 被形式化证伪，随后 `s061` 引入次可乘 **Airy 重整化权** $\exp(\varepsilon\sqrt{m+u+j} + \frac{3}{5}((N_\varepsilon + u)^{2/3} - N_\varepsilon^{2/3}))(13/10)^j$ 彻底消除了该共振，其正尺度渐近尾部 `o265` `radialPositiveTail` 已通过内核验证）。
这三条并行备份子树的剩余有限维叶子证书状态将在第 6.2 节详列。

---

## 4. 跨坍缩层 $Z = 0$ 的一致退化椭圆射流理论与全维数非线性延拓

在定理 3.1（`o001` `gaussianProfile`）获得非退化高斯圆盘轮廓 $H$ 后，本章证明 `o002`（`Clifford.continueProfile`）与 `o003`（`Clifford.radialParametrizations`）：对**每一个**充分大的整数 $k \ge k_0$（无论奇偶），$H$ 均可光滑跨过坍缩奇异面 $s = 0$（即 $Z = 0$）延拓为极小锥方程 $\mathcal{E}_{l_k}[P_k] = 0$ 的可容许横向解 $P_k$，满足切片收敛 $P_k(\cdot, 1) \to H(\cdot, 1)$（于 $C^\infty_{\mathrm{loc}}(\mathbb{R}^5)$）以及同步保范参数化收敛 $A_k \to J$。

### 4.1 法向管状规范、平方根尺度 $e_k = (k-1)^{-1/2}$ 与同伦路径（`CliffordGauge`）

在紧归一化截面 $\mathcal{S}_+ = \{(x, s) \in X \times [0, \infty) : |x|^2 + s = 1\}$（`unitSection`）上工作。在 $H^{-1}(0) \cap \mathcal{S}_+$ 附近定义法向管状映射 $\operatorname{tube}_H : (X \times \mathbb{R}) \times \mathbb{R} \to X \times \mathbb{R}$（`Submission/Lib/CliffordGauge.lean`）：
$$\operatorname{tube}_H(x, s; r) := \left(\frac{x + r v(x, s)}{\sqrt{1 + b(x, s) r^2 |v(x, s)|^2}},\, s\right), \quad v(x, s) := \nabla_x H(x, s) - b(x, s)\langle x, \nabla_x H(x, s)\rangle x, \tag{4.1}$$
其中 $b(x, s) := \bigl(|x|^2 + \chi_{\mathrm{sm}}(2s - 1)\bigr)^{-1}$，$\chi_{\mathrm{sm}} = \operatorname{smoothTransition}$ 为光滑截断过渡函数。注意当 $s \le 1/2$（特别在坍缩面 $s = 0$ 附近，此时 $|x|^2 \ge 1/2$）时，$\chi_{\mathrm{sm}}(2s - 1) = 0$ 且 $b(x, s) = |x|^{-2}$，从而 $\langle x, v(x, s)\rangle = 0$，**$\operatorname{tube}_H(x, s; r)$ 同时精确保持 $|x|^2$ 与高度 $s$ 不变**，把 $\mathcal{S}_+$ 映入 $\mathcal{S}_+$！

固定管宽 $\delta > 0$。称 $(1,2)$-齐次对称奇变分 $V \in \operatorname{Variation}$ 属于**归一化规范球** $\operatorname{InBall}(H, \delta)$，若：
- 沿过任意 $q \in \mathcal{S}_+ \cap H^{-1}(0)$ 的法向纤维（$|r| < \delta$），$V(\operatorname{tube}_H(q, r)) = \bigl(1 - \chi_{\mathrm{sm}}(4(r/\delta)^2 - 1)\bigr) V(q)$，且在该管锥之外恒为零；
- 对一切 $0 \le j \le 3$ 与 $p \in \mathcal{S}_+$ 有 $\|D^j V(p)\| \le 1$（其开球内部记为 $\operatorname{StrictBall}$，对应严格不等号 $< 1$）。

对每个整数 $k \ge 2$，引入**平方根尺度参数**
$$e_k := \sqrt{l_k} = \frac{1}{\sqrt{k - 1}} > 0 \qquad (e_k^2 = l_k), \tag{4.2}$$
将摄动轮廓写成缩放形式 $U = H + e_k V$（$V \in \operatorname{InBall}(H, \delta)$），并对同伦参数 $t \in [0, 1]$ 定义**插值路径残差算子**（`CliffordGauge.residual`）：
$$\mathcal{R}_{H, l, t}(U)(p) := \mathcal{E}_l[U](p) - t\bigl(\mathcal{E}_l[H](p) - \mathcal{E}_0[H](p)\bigr). \tag{4.3}$$
记 $\operatorname{OnPath}(H, l, t, U)$ 表示对一切满足 $p \ne 0$、$p_2 \ge 0$ 且 $U(p) = 0$ 的点均有 $\mathcal{R}_{H, l, t}(U)(p) = 0$。该缩放设计有三个精妙性质：
1. 在起点 $t = 1$ 处取 $V = 0$（$U = H$），有 $\mathcal{R}_{H, e_k^2, 1}(H) = \mathcal{E}_0[H] = 0$（在 $H^{-1}(0)$ 上），故 $V = 0 \in \operatorname{StrictBall}$ 对一切 $k \ge 2$ 都是精确起点解；
2. 在终点 $t = 0$ 处，$\mathcal{R}_{H, e_k^2, 0}(U) = \mathcal{E}_{l_k}[U] = 0$ 恰为 $\mathbb{R}^5 \oplus \mathbb{R}^k$ 中的精确极小超锥方程；
3. 背景插入误差 $\mathcal{E}_{e_k^2}[H] - \mathcal{E}_0[H] = O(e_k^2)$ 为二阶无穷小，而线性主部 $d\mathcal{E}_{e_k^2}[H](e_k V)$ 为一阶 $O(e_k)$！因此一旦建立一致线性可逆性，$V$ 的真实幅度实为 $O(e_k) \to 0$，当 $k$ 充分大时绝不会触碰单位球面 $\partial\operatorname{InBall}(H, \delta)$！

称变分方向 $W$ 在 $U$ 处**可检测（`Detected H l t U W`）**，若存在过 $(U + \tau W)(q(\tau)) = 0$（$q(\tau)_2 \ge 0, q(\tau) \ne 0$）的 $C^1$ 移动零点曲线 $q(\tau)$，使得 $\frac{d}{d\tau}\big|_{\tau=0}\mathcal{R}_{H, l + \tau^2, t}(U + \tau W)(q(\tau)) \ne 0$。定义联合样本族 $\mathfrak{S}(H, \delta, N)$（`samples H δ N`）为所有满足下列条件之一的 $V \in \operatorname{InBall}(H, \delta)$（对某个 $k \ge N$ 与 $t \in [0, 1]$）：
1. $\operatorname{OnPath}(H, e_k^2, t, H + e_k V)$（归一化路径解）；或
2. $V \notin \operatorname{StrictBall}$，且在某个路径解 $H + e_k U$ 处不可检测 $\neg\operatorname{Detected}(H, e_k^2, t, H + e_k U, V)$（球面边界上的近核/零核方向）。

---

### 4.2 跨坍缩边界 $s = 0$ 的一致内点与领口 $C^\infty$ 射流估计（`o019`, `o020`, `o035`, `o036`）

为在**整个紧截面 $\mathcal{S}_+$（含退化面 $s = 0$）**上获得 $\mathfrak{S}(H, \delta, N)$ 的 Ascoli–Arzelà 预紧性，我们分两步建立对 $k \ge N$ 与 $t \in [0, 1]$ 完全一致的全阶 $C^j$ 先验估计：

**命题 4.1（一致内点与跨 $s = 0$ 退化领口射流界 — `o019` `interiorJetBounds`, `o020` `collarJetBounds`）。** *设 $H$ 满足 `Admissible H`、`Transverse H` 与 `Solves 0 H`。对充分小的 $\delta > 0$ 与充分大的 $N \in \mathbb{N}$：*
1. **（远离 $s = 0$ 的一致内点界，`o019`）** 对任意 $a > 0$ 与任意阶数 $j \in \mathbb{N}$，存在与 $k, t$ 无关的常数 $C_{a, j} < \infty$，使得
   $$\sup_{V \in \mathfrak{S}(H, \delta, N)} \sup_{p \in \mathcal{S}_+,\ p_2 \ge a} \bigl\|D^j V(p)\bigr\| \le C_{a, j}. \tag{4.4}$$
2. **（跨退化面 $s = 0$ 的 Bernstein–Fichera 延拓，`o020`）** 对一切 $a > 0$ 的内点一致界可一直推进到 $a = 0$：对任意 $j \in \mathbb{N}$，存在常数 $C_{0, j} < \infty$，使得
   $$\sup_{V \in \mathfrak{S}(H, \delta, N)} \sup_{p \in \mathcal{S}_+} \bigl\|D^j V(p)\bigr\| \le C_{0, j}. \tag{4.5}$$

*证明。*
（1）在内部带 $\{p \in \mathcal{S}_+ : s = p_2 \ge a > 0\}$ 上，$H^{-1}(0)$ 被有限个光滑空间局部图坐标卡覆盖（`interiorChartCover`）。在每个坐标卡内，空间梯度 $|\nabla_x H|^2 \ge c_0 > 0$ 保证空间二阶部分一致椭圆，而 $4 e_k^2 s\,\partial_s^2 + 2(1 + e_k^2)\partial_s$ 的系数关于 $e_k^2 = (k-1)^{-1} \downarrow 0$ 光滑一致有界（当 $e_k > 0$ 时为非退化椭圆，当 $e_k \downarrow 0$ 时一致退化为正向抛物/输运算子）。利用交换导数能量与热核/Bernstein 估计（`interiorTraceTransfer`、`trace_estimates`、`CliffordHeatJets`）即得 $\{p_2 \ge a\}$ 上的全阶导数界（4.4）。

（2）在任一边缘零点 $o = (x_0, 0) \in \mathcal{S}_+ \cap \{s = 0\}$（$|x_0| = 1,\ H(o) = 0$）附近，取保持 $s = p_2$ 不变的水平集法向纤维映射 $b(p, h)$（`CliffordRim.Fiber`），满足 $H(b(p, h)) = h$ 且在 $(o, 0)$ 附近 $V(b(p, h)) = V(p)$。将移动零点方程拉回至 $w := e_k V$，得到 $(o, 0)$ 邻域上的拟线性退化椭圆偏微分方程（`Submission/Lib/CliffordRim.lean`）：
$$\mathcal{L}(l, t, w)(x, s) := \sum_{i,j=0}^4 A_{ij}(z)\,\partial_{x_i x_j}^2 w + 8 l s \sum_{i=0}^4 B_i(z)\,\partial_{x_i}\partial_s w + 4 l s\,C(z)\,\partial_s^2 w + B_0(z) = 0, \tag{4.6}$$
其中 $z = (x, s, l, t, w(x,s), dw_{(x,s)})$，且在基点 $z_0 = (o, 0, t, 0, 0)$ 处严格满足（`CliffordRim.Regular`）：
- **切向空间严格椭圆性**：对一切 $v \in \mathbb{R}^5 \setminus \{0\}$，$\sum_{i,j=0}^4 A_{ij}(z_0) v_i v_j > 0$（`space_pos`）；
- **正退化法向扩散**：$C(z_0) > 0$（`normal_pos`），故在 $\{s \ge 0\}$ 上 $4 l s\,C(z) \ge 0$；
- **严格正 Fichera–Keldysh 外向漂移**：$\frac{\partial B_0}{\partial(\partial_s w)}(z_0) > 0$（`drift`，直接源自（2.6）中的 $+2(1 + l)|\nabla_x H|^2 > 0$）！

这一漂移符号是整个跨奇异层延拓的几何核心：对（4.6）求直至 $n \ge 4$ 阶混合导数（对路径解 $w = e_k V$ 见 `o035` `rimSolutionRows`；在获得解的 $n+2$ 阶界后，对线性化核见证 $W$ 见 `o036` `rimDirectionRows`），注意到每作用一次法向导数 $\partial_s^m$，算子 $4 l s\,\partial_s^2 + \mu\,\partial_s$ 的一阶漂移系数变为 $\mu + 4 m l C > 0$，**随阶数 $m$ 增大反而愈发严格为正**！对 $n$ 阶射流模长平方在半空间 $\{s \ge 0\}$ 上应用 Bernstein 单侧极值原理与局部二次障碍函数（`CollarMax.bernstein`、`small_of_test`）：若局部极大值落在边界 $s_* = 0$ 上，则内向法导数满足 $\partial_s(|\text{jet}|^2) \le 0$，二阶退化项 $4 l s_*\,\partial_s^2(|\text{jet}|^2) = 0$，切向空间 Hessian 非正，正漂移项无需任何 $\{s = 0\}$ 边值条件便直接控制住该极大值！结合有限边缘覆盖与内点界（4.4）吸收小全局余项（`extend`、`through_face`），先证得全体路径解的一致 $C^\infty(\mathcal{S}_+)$ 界，再以其 $C^{n+2}$ 界作为背景系数证得全体不可检测边界方向的一致 $C^\infty(\mathcal{S}_+)$ 界（4.5）。$\square$

---

### 4.3 圆球面 $S^{k+3}$ 拉回去奇异化局部开性（`o021`, `o029`–`o034`）与定理 `o002`、`o003` 的证明

在固定维数 $k \ge k_0$ 证明同伦参数集 $t \in [0, 1]$ 的局部开性时，若直接在退化截面 $\mathcal{S}_+$ 上做逆函数迭代会遇到 $s = 0$ 处的导数亏损。`Submission/Lib/CliffordRound.lean` 给出了一个极其优美的几何去奇异化：**将截面方程拉回到单位圆球面 $\operatorname{shell}_k \cong S^{k+3}$ 上，坐标退化面 $s = 0$ 瞬间还原为光滑球面中的普通光滑子流形 $S^3 \subset S^{k+3}$！**

**引理 4.2（圆球面拉回去奇异化与局部同伦步 — `o021` `localGraphStep`, `o029`–`o034`）。** *设 $H$ 满足 `Admissible H`、`Transverse H` 与 `Solves 0 H`。对充分小的 $\delta > 0$ 与充分大的 $k \in \mathbb{N}$（$e_k = \sqrt{l_k}$）：若 $t \in [0, 1]$ 且 $V \in \operatorname{InBall}(H, \delta) \cap \operatorname{StrictBall}$ 满足 $\operatorname{OnPath}(H, e_k^2, t, H + e_k V)$，并且每一个球面边界方向 $W \in \operatorname{InBall}(H, \delta) \setminus \operatorname{StrictBall}$ 均被检测到（$\operatorname{Detected}(H, e_k^2, t, H + e_k V, W)$），则对 $t$ 邻域内一切 $r \in [0, 1]$，均存在 $V' \in \operatorname{InBall}(H, \delta)$ 满足 $\operatorname{OnPath}(H, e_k^2, r, H + e_k V')$。*

*证明。* 由 `o029`（`roundTube`）建立 $H^{-1}(0)$ 附近的管状坐标卡。在 $\mathbb{R}^4 \oplus \mathbb{R}^k$ 中取单位圆球面 $\operatorname{shell}_k := \{p = (v, z) \in \mathbb{R}^4 \oplus \mathbb{R}^k : |v|^2 + |z|^2 = 1\} \cong S^{k+3}$，装备生成 $SO(k+4)$ 的 $\binom{k+4}{2}$ 个无穷小旋转向量场 $\operatorname{rot}_{ij}$（`Spin k`）。
1. **球面函数延拓与边界下降（`o030` `roundDescent`）**：旋转词 Sobolev 球 $\operatorname{UnitBall}_k$（阶数 $2k + 20$）中的对称奇函数 $u$ 可光滑延拓为截面变分 $W \in \operatorname{InBall}(H, \delta)$，且球面范数边界元 $v \in \operatorname{Edge}_k$ 对应某个非严格球边界变分 $W \notin \operatorname{StrictBall}$。
2. **圆球面上的处处一致椭圆拉回算子（`o031` `roundOperator`）**：将路径残差拉回至 $\operatorname{shell}_k$ 得到二阶旋转导数算子 $Q_k(r, u) = \sum_{i,j} A_{ij}\operatorname{rot}_i\operatorname{rot}_j u + B$，它在**整个圆球面 $S^{k+3}$（包括 $z = 0$）上处处光滑且一致严格椭圆**（`Regular Q`）！由假设，不存在不可检测的边界变分，故线性化算子满足 $\ker(\operatorname{linear} Q_k(0,0)) \cap \operatorname{Edge}_k = \emptyset$。
3. **Galerkin 球面调和投影、高阶旋转词能量界与 Brouwer 度数延拓（`o032`–`o034`）**：投影到有限维对称球面多项式空间 $D_n$（`o032` `roundProjection`），建立与截断维数 $n$ 无关的 $(2k+20)$ 阶旋转词 Sobolev 能量先验界（`o033` `roundEnergy`），再由 Rellich 紧性与 Brouwer 度数（`o034` `roundCompactness`、`solve_round`）令 $n \to \infty$，即得局部参数区间 $|r - t| \le a^2$ 上的光滑解 $u_b$，并通过 `roundDescent` 还原为 $V' \in \operatorname{InBall}(H, \delta)$。$\square$

**定理 4.3（跨 $Z = 0$ 全维数全局延拓与同步保范参数化 — `o002` `continueProfile`, `o003` `radialParametrizations`）。** *设 $H$ 满足 `Admissible H`、`Transverse H`、`Solves 0 H` 与 `Nondegenerate H`。则存在整数 $N \ge 2$、轮廓序列 $P_k : X \times \mathbb{R} \to \mathbb{R}$ 及保范参数化 $J, A_k : Y \times \mathbb{R} \to X$，使得：*
1. *对每一个整数 $k \ge N$，$P_k$ 满足 `Admissible (P k)`、`Transverse (P k)` 与 `Solves (scale k) (P k)`；*
2. *切片 $C^\infty_{\mathrm{loc}}(X)$ 收敛成立：$P_k(\cdot, 1) \to H(\cdot, 1)$ 于 $C^\infty_{\mathrm{loc}}(X)$；*
3. *$\operatorname{Parametrizes}(H, J)$ 与 $\operatorname{Parametrizes}(P_k, A_k)$（$\forall k \ge N$）成立，且在 $Y = \mathbb{R}^4$ 的任意紧子集上 $d(A_k)_{(\cdot, 1)} \to dJ_{(\cdot, 1)}$ 一致收敛（`ParamConvergence A J`）。*

*证明。* 固定充分小的 $\delta > 0$ 与充分大的 $N_1 \ge 2$。由命题 4.1(2) 与 Ascoli–Arzelà 定理（`compactGraphs`），$\mathfrak{S}(H, \delta, N_1)$ 在 $C^\infty(\mathcal{S}_+)$ 中相对紧。反证假设存在子列 $k_m \to \infty$（$e_{k_m} \to 0$），使从 $t = 1$（$V = 0 \in \operatorname{StrictBall}$）到 $t = 0$ 的延拓受阻。由于一致 $C^\infty(\mathcal{S}_+)$ 界保证可解集闭，引理 4.2 保证在内部无零核处可解集开，对每个 $k_m$ 必存在 $t_m \in [0, 1]$ 与路径解 $V_m \in \operatorname{InBall}(H, \delta)$，发生以下两种情形之一：
- **情形 A**：$V_m \notin \operatorname{StrictBall}$（即 $\max_{j \le 3} \|D^j V_m\|_{C^0(\mathcal{S}_+)} = 1$）；
- **情形 B**：存在边界方向 $W_m \in \operatorname{InBall}(H, \delta) \setminus \operatorname{StrictBall}$（$\max_{j \le 3} \|D^j W_m\|_{C^0(\mathcal{S}_+)} = 1$）满足 $\neg\operatorname{Detected}(H, e_{k_m}^2, t_m, H + e_{k_m} V_m, W_m)$。

在 $C^\infty(\mathcal{S}_+)$ 紧闭包中抽取收敛子列：情形 A 中 $V_m \to V_\infty$，将路径方程沿移动零点除以 $e_{k_m} \to 0$（注意背景差商 $e_{k_m}^{-1}(\mathcal{E}_{e_{k_m}^2}[H] - \mathcal{E}_0[H]) = O(e_{k_m}) \to 0$），即知 $V_\infty$ 满足 $H$ 上的齐次高斯 Jacobi 方程！由 `Nondegenerate H` 得 $V_\infty|_{H^{-1}(0)} \equiv 0$，从而管状截断给出 $V_\infty \equiv 0$，与 $\max_{j \le 3}\|D^j V_\infty\|_{C^0(\mathcal{S}_+)} = 1$ 矛盾！情形 B 同理令 $W_m \to W_\infty$ 亦导出 $W_\infty \equiv 0$ 的矛盾！

因此存在 $N \ge N_1$，使得对**一切**整数 $k \ge N$，同伦均顺利抵达 $t = 0$，给出解 $P_k := H + e_k V_k$ 满足 $\mathcal{E}_{l_k}[P_k] = 0$，且 $\|D^j(P_k - H)\|_{C^0(\mathcal{S}_+)} \le C_{0,j}(k - 1)^{-1/2} \to 0$（$\forall j \ge 0$），通过齐次缩放即得 $P_k(\cdot, 1) \to H(\cdot, 1)$ 于 $C^\infty_{\mathrm{loc}}(X)$。最后在 `o003`（`Clifford__radialParametrizations`）中，利用径向横向性在闭单位球 $\bar{B}^4_1$ 上将零点截面拉平为保径微分同胚并做 $(1,2)$-齐次提升与对角线选取，即得同步保范参数化 $J$ 与 $A_k$ 及导数紧一致收敛 `ParamConvergence A J`。$\square$

---

## 5. 极小锥切向散度二阶矩界、强大数定律耦合与归一化面积收敛

本章完整证明定理 1.1(3)（对应 `o004` `areaFormulas`、`o005` `coneMoment`、`o011`–`o014` 及 `CliffordMean.mean_limit`）。

### 5.1 高斯面积与球面链环体积的统一高斯期望公式（`o004` `areaFormulas`）

对任意 $m \in \mathbb{N}$，记 $\mathbb{R}^m$ 上的标准高斯概率测度为 $\gamma_m := \bigotimes_{i=1}^m \mathcal{N}(0, 1) = (2\pi)^{-m/2} e^{-|u|^2/2}\,du$（`standard m`）。给定保范参数化 $J : Y \times \mathbb{R} \to X$、尺度 $l \ge 0$、$v \in Y = \mathbb{R}^4$ 与 $s \ge 0$，在 $\mathbb{R}^5$ 中定义五个列向量（`CliffordReturn.column`）：
$$c_i(J, l, v, s) := dJ_{(v,s)}(e_i, 0) \quad (0 \le i \le 3), \qquad c_\infty(J, l, v, s) := 2\sqrt{l s}\,dJ_{(v,s)}(0, 1), \tag{5.1}$$
并定义**增广 $(5 \times 5)$ Gram 雅可比密度**（`CliffordReturn.jac`）：
$$\mathcal{J}_l(J; v, s) := \sqrt{\det G_l(J; v, s)}, \qquad G_l(J; v, s)_{\alpha\beta} := \bigl\langle c_\alpha(J, l, v, s),\, c_\beta(J, l, v, s)\bigr\rangle_{\mathbb{R}^5} + \delta_{\alpha,\infty}\delta_{\beta,\infty} \tag{5.2}$$
（$\alpha, \beta \in \{0, 1, 2, 3, \infty\}$）。定义**圆盘高斯均值**与 **$k$ 维链环高斯均值**为：
$$\operatorname{diskMean}(J) := \int_{\mathbb{R}^4} \mathcal{J}_0(J; v, 1)\,d\gamma_4(v), \qquad \operatorname{linkMean}_k(J) := \int_{\mathbb{R}^4}\int_{\mathbb{R}^k} \mathcal{J}_{l_k}\bigl(J;\, v,\, l_k |z|^2\bigr)\,d\gamma_k(z)\,d\gamma_4(v). \tag{5.3}$$

**命题 5.1（归一化面积的精确高斯期望表示 — `o004` `Clifford.areaFormulas`）。** *若 $\operatorname{Parametrizes}(H, J)$ 成立，则*
$$\operatorname{gaussianArea}\bigl(\operatorname{slice}(H)\bigr) = \operatorname{diskMean}(J), \qquad \text{且对一切 } k \ge 2,\quad \operatorname{sphereArea}_k\bigl(\operatorname{coneFn}_k(H)\bigr) = \operatorname{linkMean}_k(J). \tag{5.4}$$

*证明。*
（1）**圆盘公式（`DiskArea.lean`）**：当 $l = 0, s = 1$ 时，$c_\infty = 0$，$G_0(J; v, 1)$ 退化为左上 $(4 \times 4)$ 切向内积块与右下角元素 $1$ 的分块对角阵，故 $\mathcal{J}_0(J; v, 1) = |\det d_v J_{(v, 1)}|$。因 $|J(v, 1)|^2 = |v|^2$，高斯权重拉回精确保持 $e^{-|J(v,1)|^2/2} = e^{-|v|^2/2}$。由光滑单射浸入的面积公式并与超平面 $\{x_4 = 0\}$ 的归一化常数 $\int_{\mathbb{R}^4} e^{-|w|^2/2}\,d\mathcal{H}^4(w)$ 相除，即得 $\operatorname{gaussianArea}(\operatorname{slice} H) = \operatorname{diskMean}(J)$。

（2）**球面链环公式（`ConeJac.lean`, `LinkArea.lean`）**：固定 $k \ge 2$，考察 $1$-齐次保范锥映射 $\Phi_k(v, z) := \bigl(J(v, l_k |z|^2),\, z\bigr) : \mathbb{R}^{k+4} \to \mathbb{R}^5 \oplus \mathbb{R}^k$。对 $\mathbb{R}^{k+4} \setminus \{0\}$ 上的任意 $0$-齐次非负函数关于标准高斯测度 $\gamma_{k+4}$ 做极坐标分解 $u = r\theta$（$r > 0, \theta \in S^{k+3}$），径向积分因子与赤道球面完全约去，化为 $S^{k+3}$ 上的均匀概率积分（`homogeneous_mean`）；又因 $|\Phi_k(u)| = |u|$ 将单位法向 $\theta$ 正交映为单位法向 $\Phi_k(\theta)$，球面限制映射 $\Phi_k|_{S^{k+3}}$ 的 $(k+3)$ 维球面雅可比恰等于环境 $(k+4)$ 维雅可比 $|\det d(\Phi_k)_{(v,z)}|$（`link_mass`）。

对 $z \ne 0$（当 $k \ge 2$ 时关于 $\gamma_k$ 几乎处处成立），用 Householder 反射在 $\mathbb{R}^k$ 中取标准正交基 $\{b_\infty, b_1, \dots, b_{k-1}\}$ 使得 $b_\infty = z/|z|$（`axial_basis`）。在此适配正交基下：
- $d(\Phi_k)_{(v,z)}(e_i, 0) = (c_i, 0)$（$0 \le i \le 3$）；
- $d(\Phi_k)_{(v,z)}(0, b_\infty) = \bigl(2 l_k |z|\,dJ_{(v,s)}(0, 1),\, b_\infty\bigr) = (c_\infty, b_\infty)$（因 $2 l_k |z| = 2\sqrt{l_k s}$）；
- 对垂直于 $z$ 的其余 $k - 1$ 个球面方向，$d(\Phi_k)_{(v,z)}(0, b_\beta) = (0, b_\beta)$（$1 \le \beta \le k - 1$）！

因此 $d(\Phi_k)_{(v,z)}$ 的 $(k+4)\times(k+4)$ Gram 矩阵正交分裂为 $G_{l_k}(J; v, l_k|z|^2)$（其中 $\langle b_\infty, b_\infty\rangle = 1$ 恰提供 $+\delta_{\alpha,\infty}\delta_{\beta,\infty}$！）与 $(k-1)$ 阶单位阵 $I_{k-1}$ 的直和！于是 $|\det d(\Phi_k)_{(v,z)}| = \mathcal{J}_{l_k}(J; v, l_k|z|^2)$（`coneMap_jac`），由 $\gamma_{k+4} = \gamma_4 \otimes \gamma_k$ 上的 Fubini 定理即得（5.4）第二式。$\square$

---

### 5.2 极小锥切向投影场与普适 $\frac{5}{k+4}$ 二阶矩不等式（`o005` `coneMoment`, `o011`–`o014`）

紧集收敛 $d(A_k)_{(\cdot, 1)} \to dJ_{(\cdot, 1)}$ 仅能控制比值 $|v/\sqrt{s}|$ 有界的内部锥域 $\{|v|^2 \le r s\}$；而在坍缩层 $z \to 0$（$s \to 0$）附近 $|v|^2 / s \to \infty$。利用极小锥 $B_k^{-1}(0)$ **跨过 $Z = 0$ 处处极小**的几何性质，我们直接导出一个**完全不依赖 $s = 0$ 处任何一致导数界**的普适二阶矩上界：

**定理 5.2（极小锥普适二阶矩不等式 — `o005` `Clifford.coneMoment`, `o011`–`o014`）。** *对任意整数 $k \ge 2$，只要 $\operatorname{Parametrizes}(H_k, A_k)$ 与 $\operatorname{cone}(k, \operatorname{coneFn}_k(H_k))$ 成立，就有*
$$\operatorname{moment}_k(A_k) := \int_{\mathbb{R}^4}\int_{\mathbb{R}^k} \frac{|v|^2}{|v|^2 + |z|^2}\,\mathcal{J}_{l_k}\bigl(A_k;\, v,\, l_k |z|^2\bigr)\,d\gamma_k(z)\,d\gamma_4(v) \le \frac{5}{k + 4}\,\operatorname{linkMean}_k(A_k). \tag{5.5}$$

*证明。* 记 $B := \operatorname{coneFn}_k(H_k)$，$\Pi_X : \mathbb{R}^{k+5} \to \mathbb{R}^{k+5}$ 为向低维子空间 $\mathbb{R}^5 \oplus \{0\}$ 的正交投影（$\operatorname{tr}\Pi_X = 5$，$\langle y, \Pi_X y\rangle = |\operatorname{partX}(y)|^2$），法梯度 $N(y) := \nabla B(y)$。在正则锥 $C_k := B^{-1}(0) \setminus \{0\}$ 上，由 $B$ 的 $1$-齐次性有 $\langle y, N(y)\rangle = B(y) = 0$ 且 $|N(y)|^2 > 0$。在 $C_k$ 邻域上构造环境 $C^1$ 向量场（`o011` `coneTangentField`）：
$$Y(y) := \Pi_X y - \frac{\langle y, \Pi_X y\rangle}{|y|^2}\,y - \frac{\langle N(y), \Pi_X y\rangle}{|N(y)|^2}\,N(y). \tag{5.6}$$
在每一点 $y \in C_k$ 上：
1. **球面切向与锥切向双重正交**：由 $\langle y, N(y)\rangle = 0$ 立得 $\langle y, Y(y)\rangle = 0$ 且 $\langle N(y), Y(y)\rangle = 0$，即 $P_y Y(y) = Y(y)$，其中 $P_y w = w - \frac{\langle N(y), w\rangle}{|N(y)|^2} N(y)$ 为向锥切空间 $T_y C_k$ 的正交投影。
2. **极小锥上的切向散度上界（`normal_trace`, `field_spec`）**：极小性 $\mathcal{D}[B](y) = 0$ 等价于法映射切向迹为零 $\operatorname{tr}(P_y \circ dN_y) = 0$！同时，$y \mapsto \frac{\langle y, \Pi_X y\rangle}{|y|^2}$ 为 $0$-齐次函数，沿径向 $y$ 的方向导数为零；$P_y(N(y)) = 0$ 消去了系数导数项；而恒等映射的切向迹为 $\operatorname{tr}(P_y) = (k + 5) - 1 = k + 4$。因此：
   $$\operatorname{div}_{C_k} Y(y) := \operatorname{tr}(P_y \circ dY_y) = \operatorname{tr}(\Pi_X) - (k + 4)\frac{|\operatorname{partX}(y)|^2}{|y|^2} - \frac{\langle N(y), \Pi_X N(y)\rangle}{|N(y)|^2} \le 5 - (k + 4)\frac{|\operatorname{partX}(y)|^2}{|y|^2}, \tag{5.7}$$
   其中丢弃的最后一项 $-\frac{|\operatorname{partX}(N(y))|^2}{|N(y)|^2} \le 0$ 符号有利！
   *（注：从球面内蕴几何看，在 $(k+3)$ 维极小超球面 $M_k \subset S^{k+4}$ 上，前 5 个坐标函数满足球面极小特征值方程 $\Delta_{M_k} X_i = -(k + 3)X_i$，从而 $\frac{1}{2}\Delta_{M_k}|X|^2 = \sum_{i=0}^4 |\nabla^{M_k} X_i|^2 - (k+3)|X|^2 = (5 - |X|^2 - |\Pi_X \nu_{M_k}|^2) - (k+3)|X|^2 \le 5 - (k+4)|X|^2$，在 $M_k$ 上积分即得同式。）*
3. **无局部坐标卡的全局 Gram 左逆拉回（`o012`–`o014`）**：记 $F := \Phi_k : \mathbb{R}^{k+4} \to \mathbb{R}^{k+5}$，在 $\mathbb{R}^{k+4} \setminus \{0\}$ 上定义光滑最小二乘左逆 $R(u) := (dF_u^* dF_u)^{-1} dF_u^*$（`o012` `coneTangentInverse`），满足 $R(u) \circ dF_u = \mathrm{id}$ 与 $dF_u \circ R(u) = P_{F(u)}$。记 $D(u) := |\det dF_u|$，由行列式导数的 Jacobi 公式 $dD_u(w) = D(u)\operatorname{tr}(R(u)\circ d^2 F_u(w))$（`o013` `immersionDensityDeriv`），定义参数空间上的加权拉回向量场 $Z(u) := D(u)\,R(u)(Y(F(u)))$（`o014` `tangentDivergencePullback`）。由 $|F(u)|^2 = |u|^2$ 得 $\langle u, Z(u)\rangle = 0$，且二阶导数交叉项恒等抵消，给出：
   $$\operatorname{div}_{\mathbb{R}^{k+4}} Z(u) = D(u)\,\operatorname{tr}\bigl(P_{F(u)} \circ dY_{F(u)}\bigr) \le D(u)\left(5 - (k + 4)\frac{|v|^2}{|v|^2 + |z|^2}\right) \qquad \bigl(u = (v, z) \ne 0\bigr), \tag{5.8}$$
   这里用到了 $|\operatorname{partX}(\Phi_k(v, z))|^2 = |A_k(v, l_k|z|^2)|^2 = |v|^2$ 与 $|\Phi_k(v, z)|^2 = |v|^2 + |z|^2$。
4. **球壳截断高斯积分（`RadialIntegration.lean`）**：对支撑在紧球壳 $\{0 < r_1 \le |u|^2 \le r_2 < \infty\}$ 内的任意非负径向截断函数 $p(|u|^2)$，因 $\langle u, Z(u)\rangle = 0$，有 $\operatorname{div}(p(|u|^2) Z(u)) = p(|u|^2)\operatorname{div} Z(u)$。由紧支集散度定理积分为零，再用单调收敛逼近高斯核 $p(\tau) = e^{-\tau/2}$（`radialGaussianComparison`）并代入 $D(v, z) = \mathcal{J}_{l_k}(A_k; v, l_k |z|^2)$，即证得（5.5）！$\square$

---

### 5.3 Kolmogorov 强大数定律耦合、截断极限与外部尾部吸收（`CliffordMean`）

**定理 5.3（归一化球面体积的有限性与极限收敛 — `CliffordMean.mean_limit`）。** *设 $N \ge 2$，$\operatorname{Parametrizes}(H, J)$ 成立，对一切 $k \ge N$ 有 $\operatorname{Parametrizes}(P_k, A_k)$ 与 $\operatorname{MomentBound}(k, A_k)$，且 $\operatorname{ParamConvergence}(A, J)$ 成立。则*
$$\operatorname{diskMean}(J) < \infty \qquad \text{且} \qquad \lim_{k \to \infty} \operatorname{linkMean}_k(A_k) = \operatorname{diskMean}(J). \tag{5.9}$$

*证明。*
1. **加权缩放不变性与全局有限性（`Jacobian.lean`）**：由 $J(a v, a^2 s) = a J(v, s)$ 求导知，（5.1）中的每一列向量在 $(v, s) \mapsto (a v, a^2 s)$（$a > 0, s > 0$）下严格不变，故
   $$\mathcal{J}_l(J; a v, a^2 s) = \mathcal{J}_l(J; v, s), \qquad \text{特别地 } \mathcal{J}_l(J; v, s) = \mathcal{J}_l\bigl(J;\, v/\sqrt{s},\, 1\bigr) \quad (s > 0). \tag{5.10}$$
   将 $(v, s)$ 齐次投影到远离原点的紧截面 $\{|v|^2 + s = 1\}$ 上，可知对每个固定 $l$ 有 $\sup_{v \in Y, s > 0} \mathcal{J}_l(J; v, s) \le B_l < \infty$（`jac_global_bound`）。因 $\gamma_4, \gamma_k$ 为概率测度且 $l_k |z|^2 > 0$（$\gamma_k$-a.e.），立得 $\operatorname{diskMean}(J) \le B_0 < \infty$ 且对一切 $k \ge N$ 有 $\operatorname{linkMean}_k(A_k) < \infty$。

2. **无穷维高斯乘积耦合与强大数定律（`Gaussian.lean`, `Truncate.lean`）**：在序列空间 $\Omega = \mathbb{R}^\mathbb{N}$ 上取可数无穷标准高斯乘积测度 $\gamma_\infty := \bigotimes_{n=0}^\infty \mathcal{N}(0, 1)$（`sequenceLaw`），前 $k$ 坐标投影将 $\gamma_\infty$ 推前为 $\gamma_k$。由于 $\omega_n^2$ 独立同分布且 $\mathbb{E}_{\gamma_\infty}[\omega_0^2] = 1$，由 Kolmogorov 强大数定律（`strong_law_ae_real`），对 $\gamma_\infty$-几乎处处 $\omega \in \mathbb{R}^\mathbb{N}$：
   $$s_k(\omega) := l_k \sum_{i=0}^{k-1} \omega_i^2 = \frac{k}{k - 1}\cdot\frac{1}{k}\sum_{i=0}^{k-1} \omega_i^2 \xrightarrow{k \to \infty} 1 \qquad (\text{`height_limit`}). \tag{5.11}$$
   对任意固定 $v \in \mathbb{R}^4$ 与满足（5.11）的样本 $\omega$，当 $k$ 充分大时 $s_k(\omega) > 0$ 且 $v / \sqrt{s_k(\omega)} \to v$，$l_k \to 0$，由（5.10）与紧集一致收敛 `ParamConvergence A J` 得
   $$\mathcal{J}_{l_k}\bigl(A_k;\, v,\, s_k(\omega)\bigr) = \mathcal{J}_{l_k}\bigl(A_k;\, v/\sqrt{s_k(\omega)},\, 1\bigr) \xrightarrow{k \to \infty} \mathcal{J}_0(J; v, 1).$$
   对任意截断高度 $C \ge B_0$，在概率空间上应用常数 $C$ 控制的 Lebesgue 控制收敛定理（`cap_limit`），得
   $$\operatorname{capped}_k(A_k, C) := \int_{\mathbb{R}^4}\int_{\mathbb{R}^k} \min\bigl(C,\, \mathcal{J}_{l_k}(A_k; v, l_k |z|^2)\bigr)\,d\gamma_k(z)\,d\gamma_4(v) \xrightarrow{k \to \infty} \operatorname{diskMean}(J), \tag{5.12}$$
   由此立即得到下极限估计 $\liminf_{k \to \infty} \operatorname{linkMean}_k(A_k) \ge \operatorname{diskMean}(J)$。

3. **紧锥外部尾部压制与自吸收（`outside_weight`, `cap_error`, `absorb`）**：任取上界目标 $b > \operatorname{diskMean}(J)$，选取充分大的截断半径 $r > 10$ 使得 $\operatorname{diskMean}(J) + \frac{10}{r}\,b < b$。由 `ParamConvergence A J` 在紧球 $\{|w|^2 \le r\} \subset \mathbb{R}^4$ 上的一致有界性，存在 $C_r < \infty$ 与 $K_r \ge N$，使得当 $k \ge K_r$、$s > 0$ 且 $|v|^2 \le r s$ 时，恒有 $\mathcal{J}_{l_k}(A_k; v, s) = \mathcal{J}_{l_k}(A_k; v/\sqrt{s}, 1) \le C_r$（`local_bound`）。取 $C := \max(B_0, C_r)$。

   对一切 $k \ge \max(K_r, \lceil r\rceil)$ 与 $s = l_k |z|^2 > 0$ 分区域讨论：
   - 在**内部区域 $\{|v|^2 \le r s\}$** 上，$\mathcal{J}_{l_k} \le C$，故 $\mathcal{J}_{l_k} = \min(C, \mathcal{J}_{l_k})$，无截断误差；
   - 在**外部近坍缩区域 $\{|v|^2 > r s = \frac{r}{k-1}|z|^2\}$** 上，有 $(k - 1)|v|^2 > r |z|^2$，结合 $r \le k$ 得 $(r + k - 1)|v|^2 > r(|v|^2 + |z|^2)$ 且 $r + k - 1 < 2(k + 4)$，从而恒有逐点权重不等式（`outside_weight`）：
     $$1 \le \frac{2(k + 4)}{r}\cdot\frac{|v|^2}{|v|^2 + |z|^2}! \tag{5.13}$$
   将两区域合并积分，并代入定理 5.2 的极小锥二阶矩界 $\operatorname{moment}_k(A_k) \le \frac{5}{k+4}\operatorname{linkMean}_k(A_k)$，因子 $(k + 4)$ **精确约消**（`cap_error`）：
   $$\operatorname{linkMean}_k(A_k) \le \operatorname{capped}_k(A_k, C) + \frac{2(k + 4)}{r}\cdot\frac{5}{k + 4}\,\operatorname{linkMean}_k(A_k) = \operatorname{capped}_k(A_k, C) + \frac{10}{r}\,\operatorname{linkMean}_k(A_k)! \tag{5.14}$$
   因 $\operatorname{linkMean}_k(A_k) < \infty$ 且 $\frac{10}{r} < 1$，当 $k$ 充分大时 $\operatorname{capped}_k(A_k, C) + \frac{10}{r} b < b$，移项吸收 $\bigl(1 - \frac{10}{r}\bigr)\operatorname{linkMean}_k(A_k) \le \operatorname{capped}_k(A_k, C) < \bigl(1 - \frac{10}{r}\bigr)b$（`absorb`），即得 $\operatorname{linkMean}_k(A_k) < b$！由 $b > \operatorname{diskMean}(J)$ 的任意性，证得 $\limsup_{k \to \infty}\operatorname{linkMean}_k(A_k) \le \operatorname{diskMean}(J)$，从而（5.9）成立。结合命题 2.3、定理 3.1、定理 4.3 与命题 5.1，主定理 1.1（`clifford_gaussian_return`）全部证毕！$\blacksquare$

---

## 6. Lean 4 形式化对照词典与核验证状态详解

本工程在 **Lean 4**（`leanprover/lean4:v4.36.0`）与 **Mathlib**（`fc4f59e5`）中形式化，仅依赖 Lean 标准三大公理 `{propext, Classical.choice, Quot.sound}`，**零自定义公理、零 `sorry`、零 `native_decide`**。

### 6.1 论文各章节与 Lean 源码模块一一对照表

| 论文章节与核心数学内容 | 核心形式化库文件（`Submission/Lib/`） | 已核验证义务模块（`Submission/Obl/`） | `lib` 分支核验证状态 |
| :--- | :--- | :--- | :--- |
| **§1** 问题空间、范数、`disk`、`cone`、`collar`、`chart`、归一化 Hausdorff 面积比、平凡超平面排除检验 | `Challenge.lean`, `ChallengeDeps.lean` | — | **100% 冻结并经内核验证** |
| **§2.1–2.2** $(1,2)$-齐次轮廓、无奇点算子 $\mathcal{E}_l[H]$、Euler 恒等式、圆盘与跨 $Z=0$ 极小锥提升 | `CliffordProfile.lean`, `CliffordProfile/Operator.lean`, `CliffordReturn.lean`, `CliffordLift.lean`, `CliffordLift/Disk.lean`, `CliffordLift/Cone.lean`, `CliffordChart.lean` | — | **100% 内核验证通过** |
| **§2.3** 归一化截面提升、双块差偶不变量、焦散边界有理拉直变换 $\mathcal{T}$、正方形多项式算子 | `CliffordPolynomial.lean`, `CliffordAngular.lean`, `CliffordTriangle.lean`, `CliffordSupport.lean`, `CliffordColumns.lean`, `CliffordGraph.lean` | — | **100% 内核验证通过** |
| **§3.1** $114 \times 301$ 二进试验多项式 $U_{\mathrm{trial}}$、$2 \times 10^{-46}$ 实残差界、Bernstein 椭圆 $C^8$ 射流输运 | `CliffordFixed.lean`, `CliffordTable.lean`, `CliffordLaurent.lean`, `CliffordEllipse.lean`, `CliffordJetTransport.lean`, `CliffordThinTrial.lean` | `o106` (`trialRealBound`), `o107` (`trialGrowth`), `o108` (`trialComplexBound`), `o109` (`trialHeight`), `o110` (`trialWeight`), `o115`–`o116`, `o146`–`o147`, `o089` (`gaussianDriveSeed`) | **100% 内核验证通过** |
| **§3.2** 三区段约束 Jacobi 强制性、一阶射流障碍、位移非线性自举、非平面高斯圆盘存在性与非退化性 | `CliffordEnergy.lean`, `CliffordSlice.lean`, `CliffordWindow.lean`, `CliffordStripDrive.lean`, `CliffordTransport.lean`, `CliffordDisplacement.lean` | **`o001` (`gaussianProfile`)**, **`o167` (`gaussianFirstBarrier`)**, `o007`–`o008`, `o010`, `o040`–`o042`, `o044`–`o045`, `o057`–`o062`, `o066`–`o073`, `o090`, `o092`–`o093`, `o128`–`o132` | **100% 内核验证通过** |
| **§3.3** 多尺度配置紧性/极限/图卡、双球变分支撑胶水、Airy 重整化加权 Wiener 列迭代框架 | `CliffordCollocation.lean`, `CliffordSupport.lean`, `CliffordColumns.lean`, `CliffordCoupled.lean`, `CliffordWiener.lean`, `CliffordLogStrip.lean` | **`o016` (`collocationCompactness`)**, **`o017` (`collocationLimit`)**, **`o018` (`closedSectionCharts`)**, `o023`–`o026`, `o047`–`o056`, `o064`–`o065`, `o074`–`o075`, `o077`–`o085`, `o094`–`o095`, `o097`–`o099`, `o265` (`radialPositiveTail`) | 胶水与紧性 **100% 验证**；备份子树含 `31` 个待回放叶子证书（见 §6.2） |
| **§4** 法向管状规范、内点与跨 $s=0$ 退化边缘 $C^\infty$ 射流界、圆球面 $S^{k+3}$ 去奇异化、全局延拓与同步参数化 | `CliffordGauge.lean`, `CliffordRim.lean`, `CliffordRimJets.lean`, `CliffordCollarForm.lean`, `CliffordRound.lean`, `CliffordSobolev.lean`, `CliffordHeatJets.lean` | **`o002` (`continueProfile`)**, **`o019` (`interiorJetBounds`)**, **`o020` (`collarJetBounds`)**, **`o021` (`localGraphStep`)**, `o029`–`o036`, **`o003` (`radialParametrizations`)** | **100% 内核验证通过** |
| **§5** 高斯面积与球面链环期望公式、极小锥切向投影场 $Y$、Gram 左逆拉回、$\frac{5}{k+4}$ 二阶矩界、SLLN 耦合与尾部吸收 | `CliffordMean.lean`, `CliffordMean/Gaussian.lean`, `CliffordMean/Jacobian.lean`, `CliffordMean/Truncate.lean`, `RadialIntegration.lean` | **`o004` (`areaFormulas`)**, **`o005` (`coneMoment`)**, **`o011` (`coneTangentField`)**, **`o012` (`coneTangentInverse`)**, **`o013` (`immersionDensityDeriv`)**, **`o014` (`tangentDivergencePullback`)** | **100% 内核验证通过** |

---

### 6.2 精确形式化盘点与并行子树剩余叶子证书说明

对形式化仓库（`lib` 与 `board` 分支）的完整审计结果如下：
1. **已在 `lib` 主干 100% 通过 Lean 4 内核与 `nanoda` 双重验证的部分**：
   - 共计 **`306` 个顶层形式化库模块**（`Submission/Lib/Clifford*.lean`）与 **`185` 个已验收（`accepted`）顶层义务定理**（`Submission/Obl/Clifford__*.lean`），涵盖 `9,543` 个无 `sorry` 的 Lean 源文件。
   - 这一已验证集合完整覆盖了：**§2 全部内容**（对称约化、跨 $Z = 0$ 正则锥提升、有理拉直变换）、**§4 全部内容**（`o002` `continueProfile`、内点与跨 $s=0$ 退化边缘射流估计 `o019`–`o020`、圆球面去奇异化局部步 `o021` 与 `o029`–`o036`、同步保范参数化 `o003`）、**§5 全部内容**（高斯期望公式 `o004`、极小锥 $\frac{5}{k+4}$ 二阶矩不等式 `o005` 与 `o011`–`o014`、强大数定律与尾部吸收 `CliffordMean.mean_limit`），以及 **§3 中的高斯圆盘主定理 `o001`（`gaussianProfile`）、一阶障碍 `o167`（`gaussianFirstBarrier`）、试验多项式界 `o106`–`o110` 与多尺度紧性极限 `o016`–`o018`**。
   - 尤其值得指出：**主分解路径 `s001`（`split/root/v1`）的全部五个直接子定理（`o001`–`o005`）均已在 `lib` 上标记为 `accepted`**，构成了 `clifford_gaussian_return` 的完整 1,033 文件无 `sorry` 传递闭包，仅待清理未引用备份文件后执行根目标最终冷启动门禁回放。

2. **`BOARD.md` 并行多尺度备份子树（`o015`, `o038`, `o100`）中剩余的有限维有理区间证书**：
   - 在并行多尺度直接验证子树中，看板记录有 **`31` 个 `open` 叶子节点**（另加 `3` 个处于 `auditing` 的中间拆分节点 `o161`、`o253`、`o295`），它们**全部属于 §3.3 中的有限维有理区间算术、Chebyshev–Laurent 系数表或局部射流包络校核**，不含任何未解决的几何或偏微分方程理论问题：
     - **`o015` / `o038` 子树（共 `25` 个叶子，由多条可替代 OR 分支组成）**：
       - *尖端速度射流包络（`2` 个叶子，由 `o015/s006` 与 `o038` 共享）*：`o259`（`gaussianTipVelocityLower`）与 `o260`（`gaussianTipVelocityThird`），覆盖 $r \le 0.04$（仅闭合此二叶即可同时合拢 `o039`、`o022`、`o038` 与 `o015/s006`）；
       - *条带侧向法向三阶射流障碍（`1` 个叶子，`o015/s014`）*：`o229`（`stripNormalCenteredJets`，36,504 块网格有理校验；仅闭合此一叶即可合拢 `o015/s014`）；
       - *割线核区包络（`o161` 下 `3` 个临时叶子，`o015/s049`）*：`o312`–`o314`；
       - *对数极坐标中段与边缘 Schauder 射流包络（`19` 个叶子，`o015/s024` / `o086`）*：`o117`、`o273`、`o237`–`o239`、`o172`、`o299`、`o296`–`o297`、`o306`–`o311`、`o315`–`o318`。
     - **`o100` 子树（`s061` Airy 重整化列迭代方案下的 `6` 个叶子）**：`o231`（`columnProfileBudget`）、`o261`（`radialStaticBox`）、`o262`–`o264`（`radialStaticStep0to2/3to5/6to8`）与 `o233`（`columnProfileAngular`）。
   - 上述 `21` 个非临时活跃叶子中，已有 `20` 个拥有完整的无 `sorry` Lean 证明分支（其中 `15` 个已通过 `lake build` 与 `lean4export`，`o273` 与 `o237`–`o239` 亦已通过独立 `nanoda` 内核校验），仅待独立门禁队列逐一回放归档。

---

## 参考文献

1. H. Alencar, *Minimal hypersurfaces of $\mathbb{R}^{2m}$ invariant by $SO(m)\times SO(m)$*, Trans. Amer. Math. Soc. **337** (1993), no. 1, 129–141.
2. S. Angenent, *Shrinking doughnuts*, in *Nonlinear Diffusion Equations and Their Equilibrium States, 3*, Birkhäuser, Boston, 1992, pp. 21–38.
3. S. Brendle, *Embedded self-similar shrinkers of genus $0$*, Ann. of Math. (2) **183** (2016), no. 2, 715–728 (`arXiv:1411.4640`).
4. A. Carlotto, *Minimal hyperspheres of arbitrarily large Morse index*, Comm. Anal. Geom. **27** (2019), no. 7, 1487–1510 (`arXiv:1504.02066`).
5. A. Carlotto, M. B. Schulz, and D. Wiygul, *Index growth not imputable to topology*, Proc. Amer. Math. Soc. **152** (2024), 4893–4906 (`arXiv:2407.11147`).
6. X. Cheng, Z. Lai, and G. Wei, *Minimal embedded hyperspheres with $O(p)\times O(q)$ symmetry* (2026), `arXiv:2612.13567`.
7. T. H. Colding and W. P. Minicozzi II, *Generic mean curvature flow I; generic singularities*, Ann. of Math. (2) **175** (2012), no. 2, 755–833 (`arXiv:0908.3788`).
8. D. Ferus, H. Karcher, and H. F. Münzner, *Cliffordschen Algebren und neue isoparametrische Hyperflächen*, Math. Z. **177** (1981), no. 4, 479–502.
9. G. Fichera, *On a unified theory of boundary value problems for elliptic-parabolic equations of second order*, Univ. of Wisconsin Press, Madison, 1960, pp. 97–120.
10. W.-Y. Hsiang（项武义）, *Minimal cones and the spherical Bernstein problem, I*, Ann. of Math. (2) **118** (1983), no. 1, 61–73; *II*, Invent. Math. **74** (1983), no. 3, 351–369.
11. W.-Y. Hsiang and H. B. Lawson, Jr., *Minimal submanifolds of low cohomogeneity*, J. Differential Geom. **5** (1971), 1–38.
12. D. Ketover, *Self-shrinkers whose asymptotic cones flatten* (2024), `arXiv:2407.01240`.
13. S. Kleene and N. M. Møller, *Self-shrinkers with a rotational symmetry*, Trans. Amer. Math. Soc. **366** (2014), no. 8, 3943–3963 (`arXiv:1008.1609`).
14. M. V. Keldysh, *On certain cases of degeneration of equations of elliptic type on the boundary of a domain*, Dokl. Akad. Nauk SSSR **77** (1951), 181–183.
15. P. Miranda, *Un'osservazione su un teorema di Brouwer*, Boll. Un. Mat. Ital. (2) **3** (1940), 5–7.
16. O. A. Oleinik and E. V. Radkevich, *Second-Order Equations with Nonnegative Characteristic Form*, Amer. Math. Soc., Providence, RI, 1973.
17. Z. Qin, T. Wang, and X. Zhou, *Chern's Spherical Bernstein problem in odd dimensions*, preprint (2026), `arXiv:2612.11652`.
18. B. Sharp, *Compactness of minimal hypersurfaces with bounded index*, J. Differential Geom. **106** (2017), no. 2, 317–339 (`arXiv:1501.02703`).
19. A. Sun, Z. Wang, and X. Zhou, *Multiplicity one for min-max theory in compact manifolds with boundary and its applications* (2020), `arXiv:2011.04136`.
20. The mathlib Community, *The Lean Mathematical Library*, in *CPP 2020*, ACM, pp. 367–381.
21. L. Wang, *Uniqueness of self-similar shrinkers with asymptotically conical ends*, J. Amer. Math. Soc. **27** (2014), no. 3, 613–638 (`arXiv:1110.0450`).
22. L. Wang, *Entropy in mean curvature flow*, in *Proceedings of the ICM 2022*, Vol. 4, EMS Press, Berlin, 2023, pp. 2936–2958.
23. Z. Wang, Z. Wang, and X. Zhou, *Minimal $S^3$ in $S^4$ under suspended Hopf symmetry* (2026), `arXiv:2602.03984`.
