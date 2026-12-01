# Three stability questions in Shaikhet (2025)

This note addresses the questions in Sections 2, 3.2 and 3.3 of Leonid Shaikhet, *About Some Unsolved Problems in the Stability Theory of Stochastic Differential and Difference Equations*. It gives an exact refutation of Hypothesis 1, an exact delayed counterexample and a replacement sufficient mean-square condition, and a sufficient stabilization condition for every fixed positive delay in equation (14) that yields Khasminskii’s exact noise threshold when the delayed drift vanishes. [Source article](https://doi.org/10.3390/axioms14060452)

## 1. Section 3.3 — Hypothesis 1 is false

The hypothesis asserts that $0<2(a-1)<\sigma^2$ implies stability in probability of zero for
$$
X_{n+1}=(a+\sigma\xi_{n+1})X_n,
$$
where the innovations are independent, centered and have unit second moment. Stability in probability here is Lyapunov stability with $\sup_{n\ge0}|X_n|$, as in the discrete version of Definition 2.

Take $a=2,\sigma=3/2$, and equiprobable independent $\xi_j=\pm1$. The hypothesis applies since $0<2<9/4$. The two factors are $7/2$ and $1/2$. By the strong law, for every deterministic $X_0\ne0$,
$$
\frac1n\log\frac{|X_n|}{|X_0|}
\longrightarrow\tfrac12\log(7/4)>0
\qquad\text{almost surely}.
$$
Given any initial-radius bound $\delta>0$, set $X_0=\min(\delta/2,1/2)$. Then $\mathbb P(\sup_n|X_n|>1)=1$ and $\mathbb P(|X_n|>1)\to1$. This contradicts stability in probability.

The same conclusion holds with Gaussian innovations, as in the Brownian derivation of the hypothesis. Take $a=10,\sigma=5$ so that $0<18<25$, and let $Z$ be standard normal. The density of $Y=Z+2$ is at most $1/\sqrt{2\pi}$. Hence $\mathbb E\log^-|Y|\le\sqrt{2/\pi}$ by integrating $-\log|y|$ on $(-1,1)$, while $\mathbb E\log^+|Y|\le\mathbb E Y^2=5$. The log factor is integrable, and
$$
\mathbb E\log|10+5Z|\ge\log5-\sqrt{2/\pi}>1/3.
$$
The strict bound follows from $\log5>4/3$, using $\log x>2(x-1)/(x+1)$ for $x>1$, and $\pi>2$. The strong law again gives almost-sure divergence in modulus for every nonzero deterministic start. This also identifies the failure in the proposed reasoning. In the notation of (22), take step size $1$ and continuous drift $9$ and volatility $5$. The exact continuous-time exponent is $9-25/2=-7/2$, while the Euler multiplier is $10+5Z$ with a strictly positive logarithmic exponent. A finite set of simulated paths cannot establish stability on the whole time horizon. Higham already derived the logarithmic criterion and the exact Rademacher convergence region. The same hypothesis appears in Shaikhet’s earlier paper, published online in December 2023. [Shaikhet 2025, equations (22)–(25) and Figure 5](https://doi.org/10.3390/axioms14060452) · [Higham 2000, §§5–6](https://webhomes.maths.ed.ac.uk/~dhigham/Publications/P40.pdf) · [Shaikhet 2024, §2.1](https://doi.org/10.3390/math12010110)

## 2. Section 2 — Persistent noise with fixed delays

### Counterexample to the universal implications

Shaikhet's equation (1) has drift $AX(t)+\sum_i B_iX(t-h_i)$ and Brownian and compensated Poisson terms with coefficients multiplying the current state. Theorem 2 requires $B_i=0$, $A+A^T\preceq-\alpha I$ and $\mu_\rho<\alpha$ for $\mu_\rho=\limsup_{t\to\infty}t^{-1}\int_0^t\rho(s)\,ds$. The Section 2 question explicitly names the nonintegrability condition (12). The example below refutes both the implication from (12) alone and the extension of Theorem 2's threshold to a deterministically exponentially stable delayed drift with $\alpha$ still calculated from $A$. [Shaikhet 2025, equations (1), (8)–(12) and Theorem 2](https://doi.org/10.3390/axioms14060452)

Consider
$$
dX(t)=[-X(t)+(3/4)X(t-1)]\,dt+X(t)\,dW(t),
\qquad X(s)=c,\quad -1\le s\le0.
$$
The noise power is $\rho=1$. Its integral over the half-line diverges and its long-run average is $1<2=\alpha$, the threshold from the delay-free drift $A=-1$.

The deterministic fundamental solution $r$ vanishes for negative time, satisfies $r(0)=1$ and solves $r'=-r+(3/4)r(\cdot-1)$. The exponential $e^{-t/8}$ dominates the initial segment of $r$ and satisfies the supersolution inequality, since $(3/4)e^{1/8}<6/7<1-1/8$. Comparison by the method of steps gives $0\le r(t)\le e^{-t/8}$. The same supersolution, multiplied by the supremum of the initial history, proves exponential stability of the deterministic delay equation. The inequalities $e^{1/8}<8/7$ and $e^{1/4}<4/3$ follow from $e^x<1/(1-x)$ for $0<x<1$. The Laplace transform is
$$
\widehat r(\ell)=(1+\ell-(3/4)e^{-\ell})^{-1}.
$$
With $\ell=1/4$, $e^{-1/4}>3/4$ gives $\widehat r(\ell)>16/11$. Cauchy–Schwarz gives $\widehat{r^2}(p)\ge (2\ell-p)\widehat r(\ell)^2$ for $0\le p<2\ell$. The mass at $p=0$ is therefore $>128/121$, and $\widehat{r^2}(1/64)>124/121>1$.

For $c=1$, the deterministic response $z$ satisfies $z(0)=1$. Stochastic variation of constants and Itô isometry give $m=z^2+r^2*m$ for $m(t)=\mathbb E|X(t)|^2$. If $m$ were bounded, Tonelli’s theorem applied at $p=1/64$ would yield
$$
(1-\widehat{r^2}(p))\widehat m(p)=\widehat{z^2}(p)>0.
$$
The left side is nonpositive. Thus $m$ is unbounded, and for history $c$ the second moment is $c^2 m$. This contradicts mean-square stability for arbitrarily small nonzero constant histories. In the autonomous scalar setting the exact criterion through the kernel mass is already known. [Appleby, Mao and Riedle 2009, Theorems 3.1–3.2](https://arxiv.org/abs/math/0703837)

### A sufficient replacement for equation (1)

Use Shaikhet’s constant matrices $A,B_i$ and fixed positive delays $h_i$. Let the Brownian motions be independent, with an independent Poisson random measure of compensator $dt\,\Pi(du)$. Let the deterministic noise matrices be measurable, multiplying the predictable state $X(t-)$. The precise model is
$$
dX(t)=\left[AX(t)+\sum_i B_iX(t-h_i)\right]dt+\sum_j C_j(t) X(t-)\,dW_j(t)+\int G(t,u)X(t-)\,\widetilde N(dt,du).
$$
Assume the power bound
$$
\sum_j C_j(t)^TC_j(t)+\int G(t,u)^TG(t,u)\,\Pi(du)\preceq\rho(t)I,
\qquad 0\le \rho\in L^1_{\mathrm{loc}}.
$$
For the deterministic fundamental matrix assume $\|R(t)\|_{\mathrm{op}}\le M e^{-\eta t}$ for $t\ge0$, with $R(t)=0$ for $t<0$, $R(0)=I$, $M\ge1$ and $\eta>0$. For jointly measurable $\mathcal F_0$-histories put $H^2=\sup_{\theta\in[-h,0]}\mathbb E|\varphi(\theta)|^2<\infty$ and $h=\max_i h_i$. On each interval of length at most $\min_i h_i$ the delayed drift is a known inhomogeneity with locally bounded second moment. For the current-state linear SDE, the squared drift and martingale maximal inequalities on a compact interval give a bound for the expected squared path supremum by Gronwall with coefficient bounded by a constant times $1+\rho$. Iterating yields local boundedness of $m$ and local integrability of $\rho m$.

The deterministic response is
$$
z(t)=R(t)\varphi(0)+\sum_i\int_{-h_i}^0R(t-h_i-\theta) B_i\varphi(\theta)\,d\theta.
$$
Minkowski’s inequality gives $(\mathbb E|z(t)|^2)^{1/2}\le DHe^{-\eta t}$ with $D=M(1+\sum_i\|B_i\|_{\mathrm{op}}(e^{\eta h_i}-1)/\eta)$. Write $L$ for the sum of the Brownian and compensated jump martingales in the equation. Integrating the defining delay equation for $R$ inside $\int_0^t R(t-s)\,dL(s)$ verifies the variation-of-constants formula $X=z+\int_0^t R(t-s)\,dL(s)$ by stochastic Fubini. On a compact time interval, $R$ is bounded and $\int\rho m$ is finite, as required for these square-integrable convolutions. In the isometries one may replace $\mathbb E|X(s-)|^2$ by $m(s)$ for Lebesgue-almost all times, since $X$ is càdlàg. The convolutions are orthogonal to the $\mathcal F_0$-measurable response, and the Brownian and compensated jump parts are orthogonal. Their isometries give
$$
m(t)\le D^2 H^2e^{-2\eta t}
+ M^2\int_0^t e^{-2\eta(t-s)}\rho(s)m(s)\,ds.
$$
Multiply by $e^{2\eta t}$ and apply Gronwall to obtain
$$
m(t)\le D^2H^2\exp\!\left(-2\eta t+M^2\int_0^t\rho(s)\,ds\right).
$$
Thus $M^2\mu_\rho<2\eta$ suffices for exponential mean-square stability from time zero, with a transient prefactor that depends on the power profile starting at zero. This includes slowly fading nonintegrable power profiles such as $\rho(t)=1/(1+t)$, since $\mu_\rho=0$. It also includes persistent constant power $0<\rho<2\eta/M^2$. Both profiles satisfy (12), illustrating why the power must be compared with the decay of the entire delayed drift. The criterion remains sufficient. Without delays, $A+A^T\preceq-\alpha I$ permits $M=1,\eta=\alpha/2$, recovering the threshold of Theorem 2 with a finite transient prefactor. [Reiß, Riedle and van Gaans 2007, variation of constants](https://www2.mathematik.hu-berlin.de/publ/pre/2005/P-05-01.pdf) · [Shaikhet 2020, Remark 3.3](https://doi.org/10.3934/dcdsb.2020077)

## 3. Section 3.2 — A stabilization condition with the exact no-delay threshold

Shaikhet asks for a generalization of the no-delay stabilization condition $0<2a<\sigma^2$ to equation (14). His Definition 2 places the supremum over all $t\ge0$ inside the probability and quantifies over all histories with norm below a deterministic radius almost surely. [Shaikhet 2025, Definition 2 and §3.2](https://doi.org/10.3390/axioms14060452)

Mackey and Nechaeva's 1994 Theorem 3.3, inequality (3.27), asserts stability for this same Itô equation and arbitrary fixed delay under $a+|b|<\sigma^2/2$. The displayed first-exit comparison and final use of Chebyshev leave a gap in the passage to the whole-path maximum. The appendix gives a counterexample to the asserted implication at $(a,b,\sigma,h)=(0,2/5,1,65)$. Mohammed and Scheutzow already gave a different sufficient criterion through an upper bound on the top Lyapunov exponent for precisely this model. Their optimized bound recovers the no-delay exponent when $b=0$. [Mackey and Nechaeva 1994, Definition 2.2, equation (3.25) and Theorem 3.3](https://www.mcgill.ca/mathematical-physiology-lab/files/mathematical-physiology-lab/1994jul_mcm_nechaeva_noise_stability_differential_delay_eqns.pdf) · [Mohammed and Scheutzow 1997, Theorem 4.3 and following remark](https://doi.org/10.1214/aop/1024404511)

**Theorem.** Consider the scalar Itô equation
$$
dX(t)=[aX(t)+bX(t-h)]\,dt+\sigma X(t)\,dW(t),\qquad h>0,
$$
with continuous $\mathcal F_0$-measurable histories and a standard $(\mathcal F_t)$-Brownian motion. Put $q=\sigma^2>0$, $m=\lceil qh\rceil$, and $\Delta=h/m$. Suppose that for some $p\in(0,1/2]$,
$$
\exp\!\left[p\left(a-\frac{(1-p)q}{2}\right)\Delta\right]
  +48(|b|\Delta)^p<1. \tag{S}
$$
Then zero is stable in probability in the sense of Definition 2, and every solution with a continuous $\mathcal F_0$-measurable history decays exponentially almost surely. At $b=0$, (S) holds exactly when $a<q/2$. In particular, in the stabilization setting $a>0$, it gives exactly Khasminskii's condition $0<2a<q$. For $b\ne0$, (S) is a conservative sufficient condition.

**Proof.** Write $c$ for the exponential in (S) and $d=6(|b|\Delta)^p$. The hypothesis $c+8d<1$ implies $a<(1-p)q/2<q/2$. Also $q\Delta\le1$. For $t_k=k\Delta$, let $I_k=[t_k,t_{k+1}]$. Since $h=m\Delta$, $I_k-h=I_{k-m}$. Put
$$
G(s,t)=\exp((a-q/2)(t-s)+\sigma(W(t)-W(s))),\qquad
D_k=\sup_{t_k\le s\le t\le t_{k+1}}G(s,t).
$$
Variation of constants on $I_k$ gives
$$
X(t)=G(t_k,t)X(t_k)+b\int_{t_k}^tG(s,t)X(s-h)\,ds.
$$
Let $Z_k=|X(t_k)|$ and $V_i=\sup_{t\in I_i}|X(t)|$, including history blocks $-m\le i<0$. For $k\ge0$ both $Z_k$ and $V_{k-m}$ are $\mathcal F_{t_k}$-measurable, including the case $m=1$. The Brownian factors use only increments on $I_k$ and are independent of $\mathcal F_{t_k}$. The exact Gaussian moment is $\mathbb E[G(t_k,t_{k+1})^p]=c$.

For $M=\sup_{0\le u\le1}|B(u)|$ with $B$ a standard Brownian motion, scaling bounds $\mathbb E[D_k^p]\le\mathbb E[e^M]$. Indeed the drift of $\log G$ is negative and the positive part of any signed Brownian increment in the block is at most twice the maximum absolute displacement from the start of the block. The coefficient after scaling is $2p\sqrt{q\Delta}\le1$. For a standard normal $N$ the reflection principle gives $\mathbb P(M>x)\le4\mathbb P(N>x)$ for $x>0$. Tail integration gives
$$
\mathbb E[e^M]\le4\mathbb E[e^N\mathbf 1_{\{N>0\}}]-1
=4e^{1/2}\Phi(1)-1<6,
$$
where $\Phi$ is the standard normal distribution function and $e^{1/2}<7/4$ by the exponential series.

First suppose $H=\mathbb E\|\varphi\|_\infty^p<\infty$. The variation-of-constants formula, subadditivity of $x^p$ on $[0,\infty)$ and independence give, for $u_k=\mathbb E Z_k^p$ and $v_i=\mathbb E V_i^p$,
$$
u_{k+1}\le c u_k+d v_{k-m},\qquad v_k\le6u_k+d v_{k-m}.
$$
The history-block entries and $u_0$ are bounded by $H$. These inequalities give finiteness of $u_k$ and $v_k$ by induction.

Let $S_k=\max\{u_k,v_{k-m}/8,\ldots,v_{k-1}/8\}$ and $\theta=\max\{c+8d,3/4+d\}$. Since $d<1/8$, $\theta<1$. Both new entries $u_{k+1}$ and $v_k/8$ are at most $\theta S_k$. Thus $S_{k+1}\le S_k$. Every entry of $S_{k+m}$ was added during the preceding $m$ updates, so $S_{k+m}\le\theta S_k$. With $S_0\le H$ it follows that
$$
v_k\le8H\theta^{\lfloor k/m\rfloor},\qquad
\mathbb P\left(\sup_{t\ge0}|X(t)|>\varepsilon\right)
\le \frac{8mH}{(1-\theta)\varepsilon^p}.
$$
The probability estimate follows from Markov's inequality and summation over the blocks. If $\|\varphi\|_\infty<\delta$ almost surely, then $H\le\delta^p$, which gives the quantifiers in Definition 2.

Put $\lambda=-\log\theta>0$. Since $m\Delta=h$, $v_k\le8H\theta^{-1}e^{-\lambda t_k/h}$. The probability that $V_k>\exp[-\lambda t_k/(2ph)]$ is at most $8H\theta^{-1}e^{-\lambda t_k/(2h)}$. This is summable in $k$. Borel–Cantelli gives almost-sure exponential decay on the entire time axis. For general continuous random histories let $A_n=\{\|\varphi\|_\infty\le n\}\in\mathcal F_0$. By linearity and uniqueness, $X\mathbf1_{A_n}$ is the solution with bounded history $\varphi\mathbf1_{A_n}$. The union of the $A_n$ has probability one.

The same estimate applies to a jointly measurable history with a finite $\mathcal F_0$-measurable upper bound $R$ on $|\varphi(s)|$ simultaneously for $s\in[-h,0]$. The delayed forcing on each step is locally integrable in time and the solution is continuous for $t\ge0$. Use $R$ for the history-block bounds and $H=\mathbb E R^p$ in the proof. A deterministic radius $\delta$ supplies such a bound in Definition 2. For almost-sure decay when $\mathbb E R^p=\infty$, localize on $\{R\le n\}$.

**Exact specialization and nonzero delay.** When $b=0$, (S) is equivalent to $a<(1-p)q/2$ for some $p\in(0,1/2]$. This is equivalent to $a<q/2$, with no dependence on $h$. For $q>0$ the explicit no-delay solution is $X(0)\exp((a-q/2)t+\sigma W(t))$. At $a=q/2$, Brownian motion has unbounded positive excursions after multiplication by any nonzero $\sigma$. At $a>q/2$ the strong law gives almost-sure exponential growth for each nonzero deterministic start. Both violate stability in the sense of Definition 2. At any $a<q/2$, one can choose $p=\min\{1/2,(q-2a)/(2q)\}$, which gives $c<1$. For that same $p$, (S) holds throughout
$$
|b|<\frac1\Delta\left(\frac{1-c}{48}\right)^{1/p}.
$$
The interval is nonempty for every fixed $h>0$.

**Coverage at high noise and an exact example.** The previous sufficient condition $q\ge\max\{8\max(a,0),2^{22}|b|,1/h\}$ implies (S) with $p=1/2$. Indeed $q\Delta\in[1/2,1]$ in this regime, so $c\le e^{-1/32}<32/33$ and $8d\le3/128$, with $32/33+3/128=4195/4224<1$. A case beyond that sufficient condition is $a=1$, $q=3$, $h=1/3$ and $b=2^{-52}$. With $p=1/4$, $c=e^{-1/96}<96/97$ and $8d<3/512$. The sum $96/97+3/512$ is strictly less than one. The deterministic characteristic equation has a root in $(1,1+b)$, so this is an example of stabilization by noise with nonzero delay feedback.

A uniform sufficient intensity for all $h>0$ also follows from this proof and Appleby and Mao's Corollary 2.3. Their Assumption 2.1 requires local Lipschitz continuity on the space of continuous histories with the supremum norm and the one-sided bound $\varphi(0)f(t,\varphi)\le K|\varphi(0)|\|\varphi\|_\infty$. The linear drift satisfies both with $K=|a|+|b|$ when $K>0$. For scalar multiplicative noise the corollary gives almost-sure exponential decay for deterministic continuous histories if $q>2K$ and $4K e^{qh}\Phi(\sqrt{qh})<q$, where $\Phi$ is the standard normal distribution function. Take $q>0$ and $q\ge\max\{16K,\,2^{22}|b|\}$. If $qh\ge1$, apply the block theorem. If $qh<1$ and $K>0$, $4K e^{qh}\Phi(\sqrt{qh})\le4Ke<16K\le q$. The case $K=0$ follows directly from the solution of the geometric Brownian equation. For stability in probability in the small-delay case, compare an almost surely $\delta$-bounded history with $\delta$ times the solution with coefficient $|b|$ and deterministic constant history $1$, driven by the same Brownian motion. The positive integrating factor gives this domination by the method of steps, and the dominating solution has finite pathwise supremum by almost-sure exponential decay. [Appleby and Mao 2005, Assumption 2.1 and Corollary 2.3, author text](https://www.academia.edu/13198991/Stochastic_stabilisation_of_functional_differential_equations) · [Publisher record](https://www.sciencedirect.com/science/article/pii/S0167691105000502)

The contribution is a set of exact checks on the claims in Shaikhet, together with a sufficient condition and a block proof with explicit whole-path bounds. An exact stability boundary for general $a,b,h$ is outside these results. The calculations in these proofs use analytic bounds and rational comparisons.

## Appendix — A fixed-delay counterexample to Mackey–Nechaeva (1994), inequality (3.27)

**Proposition.** Let $Y$ have constant history $1$ on $[-65,0]$ and satisfy

$$dY(t)=\tfrac25 Y(t-65)\,dt+Y(t)\,dW(t).$$

Then $Y(n)\to+\infty$ almost surely along the positive integers. The zero solution is therefore unstable in probability in the whole-path sense. Even the probability of exceeding any fixed positive level at the deterministic times $n$ tends to one for any strictly positive constant history. The coefficients satisfy the published sufficient inequality $a+|b|=2/5<1/2=\sigma^2/2$. [Mackey and Nechaeva 1994, Definition 2.2, equation (3.25), Theorem 3.3 and inequality (3.27)](https://www.mcgill.ca/mathematical-physiology-lab/files/mathematical-physiology-lab/1994jul_mcm_nechaeva_noise_stability_differential_delay_eqns.pdf)

Write $h=65$, $b=2/5$ and $G(s,t)=\exp(W(t)-W(s)-(t-s)/2)$. The integrating factor gives, for $t\ge u\ge0$,

$$Y(t)=G(u,t)Y(u)+b\int_u^tG(s,t)Y(s-h)\,ds.$$

The method of steps gives $Y(t)>0$ and $Y(t)\ge G(0,t)$. For $t\ge h$ let $A(t)=\int_{t-h}^tG(s,t)\,ds$ and let $\nu_t(ds)=G(s,t)\,ds/A(t)$ be the resulting probability measure on $[t-h,t]$. The function $x\mapsto x^{-1/2}$ is decreasing and convex on the positive half-line. Dropping the first, positive term in the integrating-factor formula and applying Jensen yields

$$Y(t)^{-1/2}\le (bA(t))^{-1/2}\int_{t-h}^t Y(s-h)^{-1/2}\,\nu_t(ds).$$

The pair $(A(t),\nu_t)$ depends only on Brownian increments after $t-h$. The entire delayed segment in this integral is $\mathcal F_{t-h}$-measurable. Conditioning on the Brownian increments after $t-h$ replaces each integrand $Y(s-h)^{-1/2}$ by its unconditional expectation, by independence and Tonelli. Thus

$$f(t)\le \chi\sup_{v\in[t-2h,t-h]}f(v),\qquad f(t)=\mathbb E\,Y(t)^{-1/2},\quad \chi=\mathbb E(bA_h)^{-1/2},$$

where $A_T=\int_0^T F(s)\,ds$, $F(s)=\exp(B_s-s/2)$ and $B$ is a standard Brownian motion. The law of $A(t)$ is the law of $A_h$ by Brownian time reversal on the window. Also $f(v)=1$ on $[-h,0]$ and $f(v)\le e^{3v/8}$ for $v\ge0$ by the bound $Y(v)\ge G(0,v)$.

To bound $\chi$, Brownian scaling gives $A_\infty\overset{d}=4\int_0^\infty e^{2(B_u-u)}\,du$. Dufresne's exponential-functional identity gives this law as $2/E$ for a standard exponential variable $E$. Hence $\mathbb E A_\infty^{1/2}=\sqrt{2\pi}$ and $\mathbb E(bA_\infty)^{-1/2}=\sqrt{5\pi}/4$. For $T\ge1$, the tail is $A_\infty-A_T=F(T)A'_\infty$, with $A'_\infty$ independent of $\mathcal F_T$ and of the same law as $A_\infty$. Since $1-(1+x)^{-1/2}\le\sqrt x$ for $x\ge0$,

$$\mathbb E\{A_T^{-1/2}-A_\infty^{-1/2}\}\le \sqrt{2\pi}\,\mathbb E\frac{F(T)^{1/2}}{A_T}.$$

The last expectation is at most $e^{-(T-1)/8}\mathbb E[F(1)^{1/2}/A_1]$ by $A_T\ge A_1$ and independent increments. By Jensen for the reciprocal on the unit interval,

$$\mathbb E\frac{F(1)^{1/2}}{A_1}\le\int_0^1\mathbb E\frac{F(1)^{1/2}}{F(s)}\,ds=\int_0^1e^{-1/8+s/2}\,ds\le e^{3/8}<2.$$

Thus $\chi <\sqrt{5\pi}/4+2\sqrt{5\pi}\,e^{-8}<255/256$. Indeed, $\pi<22/7$ gives $\sqrt{5\pi}/4<127/128$ and $2\sqrt{5\pi}<8$. The exponential series gives $e>8/3$ and $(8/3)^8>2048$. The bounds use exact inequalities. [Dufresne 1990, distribution of the Brownian perpetuity](https://doi.org/10.1080/03461238.1990.10413872)

Set $\theta=255/256$ and $H=e^{3h/4}$. The bound on $f$ for $0\le t<2h$ and the recurrence give $f(t)\le H\theta^{\lfloor t/(2h)\rfloor}$ for $t\ge0$. For the induction on intervals of length $h$, if $jh\le t<(j+1)h$ with $j\ge2$, the interval $[t-2h,t-h]$ lies in previous intervals and every $v$ in it satisfies $\lfloor v/(2h)\rfloor\ge\lfloor t/(2h)\rfloor-1$. For any $L>0$, Markov bounds $\mathbb P(Y(n)\le L)$ by $\sqrt L f(n)$, which is summable. Borel–Cantelli applied to all positive integer levels proves the stated divergence. Linearity scales $Y$ to any strictly positive constant history, so arbitrarily small histories violate stability.

For related work on growth, the Stratonovich model of Jüngling, D'Huys and Kinzel converts to this class of Itô equations with the usual shift in instantaneous drift. Their analysis in §IV.D gives a large-delay approximation. The later preprint of van den Bosch and Stavroulakis uses negative moments for persistence under other sufficient conditions and relates persistence to the top exponent of its linear comparison equation. The counterexample above supplies explicit finite-delay parameters and a negative-moment bound for the equation itself. [Jüngling, D'Huys and Kinzel 2015, equations (13), (26)–(28)](https://doi.org/10.1103/PhysRevE.91.062918) · [van den Bosch and Stavroulakis 2026, §§3.3 and 5.3](https://arxiv.org/abs/2610.21599)
