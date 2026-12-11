# Uniform-in-Field Riemannian Log-Sobolev Inequalities for von Mises–Fisher Measures and High-Temperature Lattice $O(N)$ Spin Models Beyond $N/(2\Delta)$

[![Verify vMF & O(N) Sharp LSI](https://github.com/lluiseriksson/vmf-on-sharp-lsi/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/vmf-on-sharp-lsi/actions/workflows/ci.yml)

Companion exact-$\mathbb{Q}/\mathbb{Z}$ verification suite and standalone pure-`Init` Lean 4.36.0 formalization for the manuscript by **Lluis Eriksson** (Independent Researcher, Östersund, Sweden).

## Main Mathematical Results

1. **Theorem 1.1 (Antipodal Extremizer & Uniform-in-Field Riemannian LSI Sandwich for $\mathrm{vMF}_N(h)$):**
   - For every $N \ge 2$ and every $h \in \mathbb{R}^N \setminus \{0\}$, the explicit non-constant antipodal function $g_*(\sigma) = \exp(-h \cdot \sigma)$ satisfies $-2 L_h g_* = (N-1)\, g_* \ln(g_*^2)$ everywhere on $\mathbb{S}^{N-1}$, proving $\rho_{\mathrm{LSI}}(\mathrm{vMF}_N(h)) \le N - 1$ (contrasting sharply with the Poincaré spectral gap $\lambda_1(\mathrm{vMF}_N(h)) = \Theta(|h|) \to \infty$, with $\lambda_1 \ge |h|/6$ for $|h| \ge 4(N-1)$).
   - **All $N \ge 3$, all $h \in \mathbb{R}^N$:** $N - 2 \le \rho_{\mathrm{LSI}}(\mathrm{vMF}_N(h)) \le N - 1$ (proved via a mode-reduction ODE contradiction, an $N$-free two-line pointwise Gaussian domination lemma, 1D Gaussian optimal transport, and exact spherical entropy disintegration).
   - **$N = 2$ (Circle $\mathbb{S}^1$), all $h \in \mathbb{R}^2$:** $\frac{1}{4} \le \rho_{\mathrm{LSI}}(\mathrm{vMF}_2(h)) \le 1$ (proved via Holley–Stroock on $|h| \le 0.69 = 69/100$ and unfolded $(-\pi, \pi)$ 1D Gaussian transport on $|h| \ge 69/100$, using the anchored Riccati bound $I_0(\kappa)^2 \le \frac{19}{25}\frac{e^{2\kappa}}{1+2\kappa}$, a self-contained 5-line Riccati proof of Birnbaum's (1942) Mills-ratio upper bound $\frac{\varphi(z)}{1-\Phi(z)} < \frac{z + \sqrt{z^2 + 4}}{2}$, the 1-line dichotomy $t > 4\kappa - 1 \ge 44/25$, a certified Dawson bound $u_0 > 13/10$, and exact-$\mathbb{Q}$ corner certification $e^{y_{\mathrm{corner}}} < 1250/627$).

2. **Theorem 1.2 (High-Temperature Lattice $O(N)$ Spin Models Beyond $N/(2\Delta)$):**
   On any graph $G = (V, E)$ of maximum degree $\Delta$ with arbitrary symmetric couplings $|J_{uv}| \le \beta$ and arbitrary unbounded external fields $h_v \in \mathbb{R}^N$:
   - **Continuous Riemannian Langevin LSI:** via the Riemannian product Otto–Reznikoff criterion, $\rho_{\mathrm{LSI}} \ge (N - 2) - \Delta\beta > 0$ for all $\beta < \frac{N - 2}{\Delta}$ ($N \ge 3$), strictly breaking Bauerschmidt–Bodineau's $\frac{N}{2\Delta}$ LSI threshold for **all $N \ge 5$** (approaching $2\times$ as $N \to \infty$), tying $\frac{N}{2\Delta}$ at $N = 4$ with explicit constant $2 - \Delta\beta$, and exactly doubling Bakry–Émery $\frac{N-2}{2\Delta}$ for all $N \ge 3$; combined with a four-line Polchinski Riemannian upgrade giving explicit continuous Riemannian Langevin LSI $\rho_{\mathrm{LSI}} \ge \rho_0(N)(1 - \|M\|_{\mathrm{op}}/N)$ up to $\frac{N}{2\Delta}$ for **all $N \ge 2$**.
   - **Geodesic-$W_2$ Contraction, $O(n\log n)$ Heat-Bath Mixing, $L^2$ Spectral Gap, Gibbs Uniqueness, Exponential Correlation Decay, and Geodesic-$W_2$–Fisher ($\mathrm{WI}$) Inequality:** hold for all $\beta < \frac{\sqrt{N(N-2)}}{\Delta}$ ($N \ge 3$), surpassing $\frac{N}{2\Delta}$ for **every $N \ge 3$** (Heisenberg $N=3$: $\frac{\sqrt{3}}{\Delta} \approx \frac{1.732}{\Delta} > \frac{1.5}{\Delta}$; $O(4)$: $\frac{2\sqrt{2}}{\Delta} \approx \frac{2.828}{\Delta} > \frac{2.0}{\Delta}$), and for $\beta < \frac{1}{\sqrt{2}\Delta}$ at $N = 2$ ($XY$).

3. **Theorem 1.3 (Kolmogorov–Vicsek Alignment Fokker–Planck):** Uniform-in-alignment relative-entropy dissipation rate $2D(N-2)$ ($N \ge 3$) and $\frac{D}{2}$ ($N = 2$), independent of alignment strength $\kappa_t \to \infty$.

4. **Theorem 1.4 (Sharp Spherical LSI Stability Equivalence & Integrated $\Gamma_2$ Cancellation):** Exact equivalence between $\rho_{\mathrm{LSI}}(\mathrm{vMF}_N(h)) = N - 1$ and the parameter-free spherical LSI deficit bound, proved across the entire exponential family via Amos's Turán inequality, plus exact vanishing of the integrated $\Gamma_2$ deficit at $\phi_* = -2 h \cdot \sigma$ and strict negativity for $\phi_c = -c\sigma_1$ ($c \in (\kappa, 2\kappa)$) across all $N \ge 2$.

## Verification Scope & Reproduction

```bash
python3 -u scripts/verify_zero_float.py
pytest -q -W error tests/test_adversarial.py
cd lean && lake build && lake env lean VmfSharpLSI/AuditAxioms.lean
```

All 39 audited Lean 4.36.0 theorems build with `-DwarningAsError=true`, zero `Mathlib`, **zero `sorryAx`**, **zero `Classical.choice`**, and **zero `Lean.ofReduceBool` (`native_decide`)**. They machine-check all algebraic identities, Riccati crossing inequalities, Birnbaum algebraic steps, Machin $\pi$ bracket, exact-$\mathbb{Q}$ $N=2$ certificates, and all-$N$ lattice threshold comparisons; the analytic calculus, optimal transport, spherical disintegration, and Markov-semigroup steps are proved self-containedly in Sections 2–3 of the manuscript.
