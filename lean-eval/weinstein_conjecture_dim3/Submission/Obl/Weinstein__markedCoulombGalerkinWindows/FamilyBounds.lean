-- Adapted from this LOT tree, o070/x0171 at deb4397, FamilyBounds.lean.
-- Adapted from this LOT tree, o060/0bf9bda at 0bf9bda, FamilyBounds.lean.
-- Adapted from this LOT tree, o060/x0157 at f64f0df, FamilyBounds.lean.
-- Adapted from this LOT tree, o058/x0146 at 5432f18, FamilyBounds.lean.
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Tactic

/-! # Uniform bounds and Lipschitz constants for families of finite vector fields -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FamilyBounds

open Set Filter
open scoped Topology NNReal

variable {X U V W : Type*} [PseudoMetricSpace X]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A common bound for the values and a common Lipschitz constant on a fixed
set, allowing the function itself to vary with the spectral window. -/
structure Bounds (S : Set X) (f : ℕ → X → U) : Prop where
  values : ∃ B : ℝ≥0, ∀ n x, x ∈ S → ‖f n x‖ ≤ B
  modulus : ∃ D : ℝ≥0, ∀ n, LipschitzOnWith D (f n) S

omit [NormedSpace ℝ U] in
theorem const_family {S : Set X} {f : X → U} {B D : ℝ≥0} (hb : ∀ x ∈ S, ‖f x‖ ≤ B)
    (hd : LipschitzOnWith D f S) : Bounds S (fun _ => f) :=
  ⟨⟨B,fun _ => hb⟩,⟨D,fun _ => hd⟩⟩

omit [NormedSpace ℝ U] in
theorem Bounds.sub {S : Set X} {f g : ℕ → X → U} (hf : Bounds S f) (hg : Bounds S g) :
    Bounds S (fun n x => f n x-g n x) := by
  obtain ⟨⟨A,ha⟩,D,hd⟩ := hf
  obtain ⟨⟨B,hb⟩,F,hf⟩ := hg
  refine ⟨⟨A+B,fun n x hx => (norm_sub_le _ _).trans (add_le_add (ha n x hx) (hb n x hx))⟩,
    D+F,fun n => (hd n).sub (hf n)⟩

omit [NormedSpace ℝ U] in
theorem Bounds.add {S : Set X} {f g : ℕ → X → U} (hf : Bounds S f) (hg : Bounds S g) :
    Bounds S (fun n x => f n x+g n x) := by
  obtain ⟨⟨A,ha⟩,D,hd⟩ := hf
  obtain ⟨⟨B,hb⟩,F,hf⟩ := hg
  refine ⟨⟨A+B,fun n x hx => (norm_add_le _ _).trans (add_le_add (ha n x hx) (hb n x hx))⟩,
    D+F,fun n => (hd n).add (hf n)⟩

theorem Bounds.project {S : Set X} {f : ℕ → X → U} (hf : Bounds S f)
    (P : ℕ → U →L[ℝ] V) {K : ℝ≥0} (hp : ∀ n, ‖P n‖ ≤ K) :
    Bounds S (fun n x => P n (f n x)) := by
  obtain ⟨⟨A,ha⟩,D,hd⟩ := hf
  refine ⟨⟨K*A,fun n x hx => ((P n).le_opNorm _).trans
    (mul_le_mul (hp n) (ha n x hx) (norm_nonneg _) K.2)⟩,K*D,?_⟩
  intro n
  have h : LipschitzWith K (P n) := (P n).lipschitzWith.weaken (show ‖P n‖₊ ≤ K from hp n)
  exact h.comp_lipschitzOnWith (hd n)

theorem Bounds.apply_op {S : Set X} {f : ℕ → X → U →L[ℝ] V} {g : ℕ → X → U}
    (hf : Bounds S f) (hg : Bounds S g) : Bounds S (fun n x => f n x (g n x)) := by
  obtain ⟨⟨A,ha⟩,D,hd⟩ := hf
  obtain ⟨⟨B,hb⟩,E,he⟩ := hg
  refine ⟨⟨A*B,fun n x hx => ((f n x).le_opNorm _).trans
    (mul_le_mul (ha n x hx) (hb n x hx) (norm_nonneg _) A.2)⟩,A*E+D*B,?_⟩
  intro n
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have dh : ‖g n x-g n y‖ ≤ E*dist x y := by simpa only [dist_eq_norm] using (he n).dist_le_mul x hx y hy
  have df : ‖f n x-f n y‖ ≤ D*dist x y := by simpa only [dist_eq_norm] using (hd n).dist_le_mul x hx y hy
  have eq : f n x (g n x)-f n y (g n y) = f n x (g n x-g n y)+(f n x-f n y) (g n y) := by
    rw [map_sub,sub_apply]
    abel
  rw [dist_eq_norm,eq]
  have b₁ := ((f n x).le_opNorm _).trans (mul_le_mul (ha n x hx) dh (norm_nonneg _) A.2)
  have b₂ := ((f n x-f n y).le_opNorm _).trans (mul_le_mul df (hb n y hy) (norm_nonneg _) (by positivity))
  simp only [NNReal.coe_add,NNReal.coe_mul]
  linarith only [norm_add_le (f n x (g n x-g n y)) ((f n x-f n y) (g n y)),b₁,b₂,
    mul_assoc (D:ℝ) (dist x y) (B:ℝ),mul_comm (dist x y) (B:ℝ),
    mul_assoc (D:ℝ) (B:ℝ) (dist x y),mul_assoc (A:ℝ) (E:ℝ) (dist x y)]

section Adjoint

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem Bounds.adjoint {S : Set X} {f : ℕ → X → Y →L[ℝ] Y} (hf : Bounds S f) :
    Bounds S (fun n x => (f n x).adjoint) := by
  obtain ⟨⟨A,ha⟩,D,hd⟩ := hf
  refine ⟨⟨A,fun n x hx => by simpa only [ContinuousLinearMap.adjoint.norm_map] using ha n x hx⟩,D,?_⟩
  intro n
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [ContinuousLinearMap.adjoint.isometry.dist_eq]
  exact (hd n).dist_le_mul x hx y hy

end Adjoint

omit [NormedSpace ℝ U] in
/-- A common Lipschitz constant makes pointwise convergence uniform on a
compact observation set. The outputs of all windows have a common compact range. -/
theorem compact_family {S : Set X} (hS : IsCompact S) (f : ℕ → X → U) {D : ℝ≥0}
    (hd : ∀ n, LipschitzOnWith D (f n) S) (f₀ : X → U) (cf₀ : ContinuousOn f₀ S)
    (conv : ∀ x ∈ S, Tendsto (fun n => f n x) atTop (𝓝 (f₀ x))) :
    TendstoUniformlyOn f f₀ atTop S ∧ ∃ K : Set U, IsCompact K ∧ ∀ n x, x ∈ S → f n x ∈ K := by
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let F (n : ℕ) : C(S,U) := ⟨fun x => f n x,(lipschitzOnWith_iff_restrict.mp (hd n)).continuous⟩
  let G : C(S,U) := ⟨fun x => f₀ x,continuousOn_iff_continuous_domRestrict.mp cf₀⟩
  have lip (n : ℕ) : LipschitzWith D (F n) := lipschitzOnWith_iff_restrict.mp (hd n)
  have eqc := (LipschitzWith.uniformEquicontinuous (fun n => (F n : S → U)) D lip).equicontinuous
  have unif : TendstoUniformly (fun n => (F n : S → U)) G atTop :=
    UniformFun.tendsto_iff_tendstoUniformly.mp ((eqc.tendsto_uniformFun_iff_pi atTop G).mpr
      (tendsto_pi_nhds.mpr fun x => conv x x.property))
  refine ⟨tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr unif,?_⟩
  have lim : Tendsto F atTop (𝓝 G) := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    (fun _ _ => unif.tendstoUniformlyOn)
  let T := insert G (range F)
  let ev (q : C(S,U) × S) := q.1 q.2
  refine ⟨ev '' (T ×ˢ univ),(lim.isCompact_insert_range.prod isCompact_univ).image continuous_eval,?_⟩
  intro n x hx
  exact ⟨(F n,⟨x,hx⟩),⟨mem_insert_of_mem _ (mem_range_self n),mem_univ _⟩,rfl⟩

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FamilyBounds
