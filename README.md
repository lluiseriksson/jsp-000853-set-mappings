# JSP-000853 (Erdős Problem #1025) — Free Sets of Pair Mappings in Lean 4

Clean-room, kernel-verified Lean `v4.31.0` formalization of the complete two-sided resolution of **Erdős Problem #1025** (`JSP-000853`), originally posed by Paul Erdős and András Hajnal (1958) and settled by **Joel Spencer** (1972, lower bound) and **David Conlon, Jacob Fox, and Benny Sudakov** (2016, sharp upper bound).

## Mathematical Statement

Let $f$ map every unordered pair $\{x, y\}$ of elements of $\{1, \dots, n\}$ to an element $f(x, y) \in \{1, \dots, n\} \setminus \{x, y\}$. A subset $X \subseteq \{1, \dots, n\}$ is **independent** (free) if $f(x, y) \notin X$ for all distinct $x, y \in X$. Let $g(n)$ be the largest integer such that every such mapping $f$ admits an independent set of size at least $g(n)$. Then:
$$g(n) = \Theta(\sqrt{n}).$$

## Formalized Target Theorems

All target theorems are exported in `Jsp000853` (`Jsp000853/LowerBound.lean`, `Jsp000853/UpperBound.lean`, `Jsp000853/Main.lean`):

- `Erdos1025.erdos_1025_spencer_lower`: for every $n \ge 1$, $\frac{1}{2}\sqrt{n} \le g(n)$ (Spencer 1972, via exact finite `Finset.powerset` expectation with zero `MeasureTheory` + deletion of bad pair images).
- `Erdos1025.erdos_1025_cfs_upper`: for every $n \ge 4$, $g(n) \le 3\sqrt{n}$ (Conlon–Fox–Sudakov 2016, via explicit $m \times m$ grid corner mapping $f(a, b) = \mathrm{row}(\min) \cdot m + \mathrm{col}(\max)$ and row/column injectivity).
- `Erdos1025.erdos_1025`: `(fun n : ℕ => (g n : ℝ)) =Θ[atTop] fun n : ℕ => Real.sqrt n`.

## Verification

- **Toolchain:** `leanprover/lean4:v4.31.0` with official `mathlib` `v4.31.0` only.
- **Command:** `lake build && lake env lean Jsp000853/Audit.lean`
- **Axioms:** strictly standard `[propext, Classical.choice, Quot.sound]`; zero `sorry`, `admit`, `native_decide`, or custom axioms.

## Attribution & Disclosure

- **Original problem:** P. Erdős and A. Hajnal, [ErHa58] *On the structure of set mappings*, Acta Math. Acad. Sci. Hungar. (1958), 111–133; P. Erdős [Er71].
- **Mathematical proofs:** J. Spencer, [Sp72] *Turán's theorem for $k$-graphs*, Discrete Math. (1972), 183–186; D. Conlon, J. Fox, and B. Sudakov, [CFS16] *Short proofs of some extremal results II*, J. Combin. Theory Ser. B (2016), 173–196.
- **Lean 4 formalization:** Lluis Eriksson (Independent Researcher, Östersund, Sweden; `editor@airr.science`), developed with transparent AI assistance (Google Antigravity). Code is MIT-licensed; documentation is CC-BY-4.0.
