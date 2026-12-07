import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Basic
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Integral
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Euclid

/-!
# Definitions for §4 (the mollifier `J` on `M` and the Sobolev toolkit)

Shared definitions of the `CoreA*` files.

* Euclidean: partial derivatives along words `pd`, first partials `dk`, the class `SC` of smooth
  compactly supported functions, the Euclidean Sobolev norms `Nm`, the mollifier-type operators
  `Mop ε a b F = a · (η_ε * (b · F))`, and differential operators given as lists of monomials
  `c · ∂^β` (`Mono`, `DOapp`, `dP`, `dC`, `mulP`).
* On `M`: a linear projection `projC` onto the continuous functions, the chart pieces `aL`, `bL`
  and the chart mollifiers `Jl`, `J0`, and the mollifier `Atlas.J`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time

namespace CA

/-! ## Euclidean definitions -/

/-- The partial derivative of `g` along the word `β` (iterated derivative applied to the standard
basis vectors `eb (β 0), …, eb (β (n-1))`). -/
noncomputable def pd {n : ℕ} (β : Fin n → Fin 2) (g : R2 → ℝ) (z : R2) : ℝ :=
  iteratedFDeriv ℝ n g z (fun m => eb (β m))

/-- The first partial derivative `∂_k g`. -/
noncomputable def dk (k : Fin 2) (g : R2 → ℝ) (z : R2) : ℝ :=
  fderiv ℝ g z (eb k)

/-- Smooth with compact support. -/
def SC (g : R2 → ℝ) : Prop := ContDiff ℝ ∞ g ∧ HasCompactSupport g

/-- The squared Euclidean Sobolev norm of order `m`: `∑_{r ≤ m} ∫ |D^r g|²` (Hilbert–Schmidt). -/
noncomputable def Nm (m : ℕ) (g : R2 → ℝ) : ℝ :=
  ∑ r ∈ Finset.range (m + 1), ∫ z, hs2 r g z

/-- The mollifier-type operator `F ↦ a · (η_ε * (b · F))`. -/
noncomputable def Mop (ε : ℝ) (a b F : R2 → ℝ) (z : R2) : ℝ :=
  a z * conv ε (fun y => b y * F y) z

/-- A monomial differential operator `c · ∂^β` (with `β` a word of length `r`). -/
structure Mono where
  r : ℕ
  c : R2 → ℝ
  β : Fin r → Fin 2

/-- Application of a monomial. -/
noncomputable def Mono.app (t : Mono) (G : R2 → ℝ) (z : R2) : ℝ :=
  t.c z * pd t.β G z

/-- Application of a differential operator given as a list of monomials. -/
noncomputable def DOapp (P : List Mono) (G : R2 → ℝ) (z : R2) : ℝ :=
  (P.map (fun t => t.app G z)).sum

/-- `∂_k ∘ (c ∂^β) = (∂_k c) ∂^β + c ∂^{k :: β}`. -/
noncomputable def Mono.dk (k : Fin 2) (t : Mono) : List Mono :=
  [⟨t.r, fun y => fderiv ℝ t.c y (eb k), t.β⟩, ⟨t.r + 1, t.c, Fin.cons k t.β⟩]

/-- The operator `∂_k ∘ P`. -/
noncomputable def dP (k : Fin 2) (P : List Mono) : List Mono :=
  P.flatMap (Mono.dk k)

/-- The operator `[∂_k, P]` (coefficientwise derivative). -/
noncomputable def dC (k : Fin 2) (P : List Mono) : List Mono :=
  P.map (fun t => ⟨t.r, fun y => fderiv ℝ t.c y (eb k), t.β⟩)

/-- The operator `v · P`. -/
noncomputable def mulP (v : R2 → ℝ) (P : List Mono) : List Mono :=
  P.map (fun t => ⟨t.r, fun y => v y * t.c y, t.β⟩)

/-! ## Definitions on `M` -/

/-- The subspace of continuous functions. -/
def contSub (M : Type*) [TopologicalSpace M] : Submodule ℝ (M → ℝ) where
  carrier := {f | Continuous f}
  add_mem' := fun hf hg => hf.add hg
  zero_mem' := continuous_const
  smul_mem' := fun c _ hf => hf.const_smul c

/-- A linear projection of all functions onto the continuous functions. -/
noncomputable def projC (M : Type*) [TopologicalSpace M] : (M → ℝ) →ₗ[ℝ] (M → ℝ) :=
  (contSub M).subtype ∘ₗ
    Submodule.projectionOnto (contSub M) _ (Classical.choose_spec (contSub M).exists_isCompl)

section
variable {M : Type*} [TopologicalSpace M] (A : Atlas M)

/-- The square root of the density. -/
noncomputable def rho (l : A.ι) (z : R2) : ℝ := Real.sqrt (A.dens l z)

/-- `σ_l / √dens_l` in chart `l`, extended by zero. -/
noncomputable def aL (l : A.ι) : R2 → ℝ :=
  A.ext0 l (fun y => A.σ l ((A.ch l).symm y) * (rho A l y)⁻¹)

/-- `√dens_l · σ_l` in chart `l`, extended by zero. -/
noncomputable def bL (l : A.ι) : R2 → ℝ :=
  A.ext0 l (fun y => rho A l y * A.σ l ((A.ch l).symm y))

open Classical in
/-- The chart mollifier `σ_l T_l σ_l`: in chart `l` it is `aL · (η_ε * (bL · f̂_l))`. -/
noncomputable def Jl (ε : ℝ) (l : A.ι) (f : M → ℝ) (x : M) : ℝ :=
  if x ∈ (A.ch l).source then Mop ε (aL A l) (bL A l) (A.hat l f) (A.ch l x) else 0

/-- The mollifier on continuous functions: `∑_l σ_l T_l σ_l`. -/
noncomputable def J0 (ε : ℝ) (f : M → ℝ) (x : M) : ℝ :=
  ∑ l, Jl A ε l f x

end

end CA

/-- The mollifier on `M` at scale `ε` (symmetric for the reference integral). -/
noncomputable def Atlas.J {M : Type*} [TopologicalSpace M] (A : Atlas M) (ε : ℝ) (f : M → ℝ) :
    M → ℝ :=
  if 0 < ε then CA.J0 A ε (CA.projC M f) else CA.projC M f

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
