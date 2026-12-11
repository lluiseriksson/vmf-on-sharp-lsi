# Uniform-in-Field Riemannian Log-Sobolev Inequalities for von Mises–Fisher Measures and Breaking the $N/(2\Delta)$ Barrier for Lattice $O(N)$ Spin Models

[![Verify vMF & O(N) Sharp LSI](https://github.com/lluiseriksson/vmf-on-sharp-lsi/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/vmf-on-sharp-lsi/actions/workflows/ci.yml)

Companion exact-$\mathbb{Q}/\mathbb{Z}$ verification suite and standalone pure-`Init` Lean 4.36.0 formalization for the manuscript by **Lluis Eriksson** (Independent Researcher, Östersund, Sweden).

## Main Mathematical Results

1. **Theorem 1 (Antipodal Extremizer & Uniform-in-Field Riemannian LSI Sandwich for $\mathrm{vMF}_N(h)$):**
   - For every $N \ge 2$ and every $h \in \mathbb{R}^N \setminus \{0\}$, the explicit non-constant antipodal function $g_*(\sigma) = \exp(-h \cdot \sigma)$ satisfies $-2 L_h g_* = (N-1)\, g_* \ln(g_*^2)$ everywhere on $\mathbb{S}^{N-1}$, proving $\rho_{\mathrm{LSI}}(\mathrm{vMF}_N(h)) \le N - 1$ (contrasting sharply with the Poincaré spectral gap $\lambda_1(\mathrm{vMF}_N(h)) = \Theta(|h|) \to \infty$).
   - **All $N \ge 3$, all $h \in \mathbb{R}^N$:** $N - 2 \le \rho_{\mathrm{LSI}}(\mathrm{vMF}_N(h)) \le N - 1$ (proved via a mode-reduction ODE contradiction, an $N$-free two-line pointwise Gaussian domination lemma, 1D Gaussian optimal transport, and exact spherical entropy disintegration).
   - **$N = 2$ (Circle $\mathbb{S}^1$), all $h \in \mathbb{R}^2$:** $\frac{1}{4} \le \rho_{\mathrm{LSI}}(\mathrm{vMF}_2(h)) \le 1$ (proved via Holley–Stroock on $|h| \le \frac{69}{100}$ and unfolded $(-\pi, \pi)$ 1D Gaussian transport + Riccati $I_0(\kappa) \le e^\kappa/\sqrt{1+2\kappa}$ + Dawson $u_0 > \frac{13}{10}$ + exact rational corner certification on $|h| \ge \frac{69}{100}$).

2. **Theorem 2 (Breaking the $N/(2\Delta)$ Barrier for Lattice $O(N)$ Spin Models):**
   On any graph $G = (V, E)$ of maximum degree $\Delta$ with arbitrary symmetric couplings $|J_{uv}| \le \beta$ and arbitrary unbounded external fields $h_v \in \mathbb{R}^N$:
   - **Geodesic-$W_2$ Dobrushin–Marton Contraction, Joint Talagrand $T_2$, Sub-Gaussian Concentration & Gibbs Uniqueness:** holds for all $\beta < \frac{\sqrt{N(N-2)}}{\Delta}$ ($N \ge 3$), strictly breaking Bauerschmidt–Bodineau's $\frac{N}{2\Delta}$ barrier for **every $N \ge 3$** (Heisenberg $N=3$: $\frac{\sqrt{3}}{\Delta} \approx \frac{1.732}{\Delta} > \frac{1.5}{\Delta}$; $O(4)$: $\frac{2\sqrt{2}}{\Delta} \approx \frac{2.828}{\Delta} > \frac{2.0}{\Delta}$), and for $\beta < \frac{1}{\sqrt{2}\Delta}$ at $N = 2$ (XY).
   - **Continuous Riemannian Langevin LSI:** via Otto–Reznikoff, $\rho_{\mathrm{LSI}} \ge (N - 2) - \Delta\beta > 0$ for all $\beta < \frac{N - 2}{\Delta}$ ($N \ge 3$), strictly breaking $\frac{N}{2\Delta}$ for all $N \ge 5$, exactly doubling Bakry–Émery $\frac{N-2}{2\Delta}$ for all $N \ge 3$, and upgrading Polchinski RG to continuous Riemannian Langevin LSI up to $\frac{N}{2\Delta}$ for $N = 2, 3, 4$.

3. **Theorem 3 (Kolmogorov–Vicsek Alignment Fokker–Planck):** Uniform-in-alignment relative-entropy dissipation rate $2(N-2)$ ($N \ge 3$) and $\frac{1}{2}$ ($N = 2$), independent of alignment strength $\kappa \to \infty$.

4. **Theorem 4 (Sharp Spherical LSI Stability Equivalence & Integrated $\Gamma_2$ Cancellation):** Exact equivalence between $\rho_{\mathrm{LSI}}(\mathrm{vMF}_N(h)) = N - 1$ and the parameter-free spherical LSI deficit bound, proved across the entire exponential family, plus exact vanishing of the integrated $\Gamma_2$ deficit at $\phi_* = -2 h \cdot \sigma$.

## Reproducing All Checks

```bash
python3 -u scripts/verify_zero_float.py
pytest -q -W error tests/test_adversarial.py
cd lean && lake build && lake env lean VmfSharpLSI/AuditAxioms.lean
```

All 33 audited Lean 4.36.0 theorems build with `-DwarningAsError=true`, zero `Mathlib`, **zero `sorryAx`**, **zero `Classical.choice`**, and **zero `Lean.ofReduceBool` (`native_decide`)**.
