import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
Adapted from: here:o202 (session x0698).
Exact occupied-cell geometry and original-law norm transfer.
The function-level Remez hypothesis is explicit; no polynomial or density axiom is introduced.
-/

namespace Submission.Lib.K4FiniteCellNorm

open MeasureTheory Set

/-- One half-open coordinate cube in the normalized integer grid. -/
noncomputable def unitMeshCube (H : ℕ) (p : Fin 3 → Fin H) : Set (Fin 3 → ℝ) :=
  univ.pi (fun j => Ico ((p j : ℝ) / (H : ℝ)) (((p j : ℝ) + 1) / (H : ℝ)))

lemma measurableSet_unitMeshCube (H : ℕ) (p : Fin 3 → Fin H) :
    MeasurableSet (unitMeshCube H p) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

lemma unitMeshCube_disjoint {H : ℕ} (hH : 0 < H)
    {p q : Fin 3 → Fin H} (hpq : p ≠ q) : Disjoint (unitMeshCube H p) (unitMeshCube H q) := by
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  obtain ⟨j, hj⟩ := not_forall.mp (show ¬∀ j, p j = q j from fun hh => hpq (funext hh))
  have horder (a b : Fin H) (hab : a < b) :
      Disjoint (Ico ((a : ℝ) / (H : ℝ)) (((a : ℝ) + 1) / (H : ℝ)))
        (Ico ((b : ℝ) / (H : ℝ)) (((b : ℝ) + 1) / (H : ℝ))) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast (show (a : ℕ) + 1 ≤ b from hab)
    have hh := div_le_div_of_nonneg_right hab' hH'.le
    linarith [hx.2, hy.1]
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hxj := mem_univ_pi.mp hx j
  have hyj := mem_univ_pi.mp hy j
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · exact Set.disjoint_left.mp (horder (p j) (q j) hlt) hxj hyj
  · exact Set.disjoint_left.mp (horder (q j) (p j) hgt) hyj hxj

lemma unitMeshCube_volume {H : ℕ} (hH : 0 < H) (p : Fin 3 → Fin H) :
    volume (unitMeshCube H p) = ENNReal.ofReal (1 / (H : ℝ) ^ 3) := by
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  rw [unitMeshCube, Real.volume_pi_Ico]
  have hlen (x : ℝ) : (x + 1) / (H : ℝ) - x / H = 1 / H := by ring
  simp only [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity), one_div_pow]

lemma unitMeshCube_subset {H : ℕ} (hH : 0 < H) (p : Fin 3 → Fin H) :
    unitMeshCube H p ⊆ Icc (0 : Fin 3 → ℝ) 1 := by
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  intro x hx
  refine ⟨?_, ?_⟩
  · intro j
    exact (by positivity : (0 : ℝ) ≤ (p j : ℕ) / (H : ℝ)).trans (mem_univ_pi.mp hx j).1
  · intro j
    have hp : (p j : ℝ) + 1 ≤ H := by exact_mod_cast (p j).isLt
    have hh : ((p j : ℝ) + 1) / H ≤ 1 := (div_le_iff₀ hH').mpr (by linarith)
    exact (mem_univ_pi.mp hx j).2.le.trans hh

lemma unitMeshCube_near_witness {H : ℕ} (hH : 0 < H)
    (p : Fin 3 → Fin H) (w x : Fin 3 → ℝ)
    (hx : x ∈ unitMeshCube H p)
    (hw : ∀ j, |(p j : ℕ) - (H : ℝ) * w j| ≤ 1) :
    ∀ j, |x j - w j| ≤ 2 / (H : ℝ) := by
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  intro j
  have hj := mem_univ_pi.mp hx j
  have hx' : |x j - (p j : ℕ) / (H : ℝ)| ≤ 1 / H := by
    rw [abs_of_nonneg (sub_nonneg.mpr hj.1)]
    have hlen : ((p j : ℝ) + 1) / (H : ℝ) - (p j : ℝ) / H = 1 / H := by ring
    linarith [hj.2]
  have hw' : |(p j : ℕ) / (H : ℝ) - w j| ≤ 1 / H := by
    have heq : (p j : ℕ) / (H : ℝ) - w j = ((p j : ℕ) - (H : ℝ) * w j) / H := by
      field_simp
    rw [heq, abs_div, abs_of_pos hH']
    exact div_le_div_of_nonneg_right (hw j) hH'.le
  exact (abs_sub_le (x j) ((p j : ℕ) / (H : ℝ)) (w j)).trans
    ((add_le_add hx' hw').trans_eq (by ring))

lemma unitMeshUnion_volume {H : ℕ} (hH : 0 < H) (S : Finset (Fin 3 → Fin H)) :
    volume (⋃ p ∈ S, unitMeshCube H p) = ENNReal.ofReal ((S.card : ℝ) / (H : ℝ) ^ 3) := by
  have hd : (S : Set (Fin 3 → Fin H)).PairwiseDisjoint (unitMeshCube H) :=
    fun p _ q _ hpq => unitMeshCube_disjoint hH hpq
  rw [measure_biUnion_finset hd (fun p _ => measurableSet_unitMeshCube H p)]
  simp_rw [unitMeshCube_volume hH]
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  ring


end Submission.Lib.K4FiniteCellNorm

namespace Submission.Lib.K4FiniteCellNorm

open MeasureTheory Set

/-- Finite cell filling turns a Remez bound into a comparison from observed
witnesses, allowing the controlled variation across each cell. -/
lemma mesh_function_bound_of_witnesses {H : ℕ} (hH : 0 < H)
    (S : Finset (Fin 3 → Fin H)) (w : (Fin 3 → Fin H) → Fin 3 → ℝ)
    (f : (Fin 3 → ℝ) → ℝ) {θ E L R : ℝ} (hE : 0 ≤ E) (hL : 0 ≤ L)
    (hdensity : θ ≤ (S.card : ℝ) / (H : ℝ) ^ 3)
    (hw : ∀ p ∈ S, w p ∈ Icc (0 : Fin 3 → ℝ) 1)
    (hround : ∀ p ∈ S, ∀ j, |(p j : ℕ) - (H : ℝ) * w p j| ≤ 1)
    (hfit : ∀ p ∈ S, |f (w p)| ≤ E)
    (hLip : ∀ x ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ y ∈ Icc (0 : Fin 3 → ℝ) 1,
      ∀ δ : ℝ, 0 ≤ δ → (∀ j, |x j - y j| ≤ δ) → |f x - f y| ≤ L * δ)
    (hRemez : ∀ (U : Set (Fin 3 → ℝ)) (A : ℝ), 0 ≤ A →
      U ⊆ Icc (0 : Fin 3 → ℝ) 1 → ENNReal.ofReal θ ≤ volume U →
      (∀ z ∈ U, |f z| ≤ A) → ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |f z| ≤ R * A) :
    ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |f z| ≤ R * (E + 2 * L / (H : ℝ)) := by
  let U := ⋃ p ∈ S, unitMeshCube H p
  have hU : U ⊆ Icc (0 : Fin 3 → ℝ) 1 := by
    intro x hx
    obtain ⟨p, hp, hx⟩ := mem_iUnion₂.mp hx
    exact unitMeshCube_subset hH p hx
  have hmass : ENNReal.ofReal θ ≤ volume U := by
    rw [show volume U = ENNReal.ofReal ((S.card : ℝ) / (H : ℝ) ^ 3) from unitMeshUnion_volume hH S]
    exact ENNReal.ofReal_le_ofReal hdensity
  have hpoint (x : Fin 3 → ℝ) (hx : x ∈ U) : |f x| ≤ E + 2 * L / (H : ℝ) := by
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx
    have hvar := hLip x (hU hx) (w p) (hw p hp) (2 / H) (by positivity)
      (unitMeshCube_near_witness hH p (w p) x hxp (hround p hp))
    have heq : L * (2 / (H : ℝ)) = 2 * L / H := by ring
    rw [heq] at hvar
    calc
      |f x| ≤ |f x - f (w p)| + |f (w p)| := by
        simpa only [sub_add_cancel] using abs_add_le (f x - f (w p)) (f (w p))
      _ ≤ _ := by linarith [hvar, hfit p hp]
  exact hRemez U _ (by positivity) hU hmass hpoint

/-- Original-law caps on finite cells provide the filling for a Remez
comparison of the observed function, with no continuous density assertion. -/
lemma mesh_function_bound_from_event {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {H : ℕ} (hH : 0 < H) (E₀ : Set Ω)
    (tag : Ω → Fin 3 → Fin H) (u : Ω → Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ)
    {θ E L C R : ℝ} (_hθ : 0 < θ) (hE : 0 ≤ E) (hL : 0 ≤ L) (hC : 0 < C)
    (hmass : ENNReal.ofReal (C * θ) ≤ μ E₀)
    (hcap : ∀ p, μ {ω | ω ∈ E₀ ∧ tag ω = p} ≤ ENNReal.ofReal (C / (H : ℝ) ^ 3))
    (hu : ∀ ω ∈ E₀, u ω ∈ Icc (0 : Fin 3 → ℝ) 1)
    (hround : ∀ ω ∈ E₀, ∀ j, |(tag ω j : ℕ) - (H : ℝ) * u ω j| ≤ 1)
    (hfit : ∀ ω ∈ E₀, |f (u ω)| ≤ E)
    (hLip : ∀ x ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ y ∈ Icc (0 : Fin 3 → ℝ) 1,
      ∀ δ : ℝ, 0 ≤ δ → (∀ j, |x j - y j| ≤ δ) → |f x - f y| ≤ L * δ)
    (hRemez : ∀ (U : Set (Fin 3 → ℝ)) (A : ℝ), 0 ≤ A →
      U ⊆ Icc (0 : Fin 3 → ℝ) 1 → ENNReal.ofReal θ ≤ volume U →
      (∀ z ∈ U, |f z| ≤ A) → ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |f z| ≤ R * A) :
    ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |f z| ≤ R * (E + 2 * L / (H : ℝ)) := by
  classical
  let S : Finset (Fin 3 → Fin H) := Finset.univ.filter (fun p => ∃ ω ∈ E₀, tag ω = p)
  have hex (p : Fin 3 → Fin H) (hp : p ∈ S) : ∃ ω ∈ E₀, tag ω = p :=
    (Finset.mem_filter.mp hp).2
  let w : (Fin 3 → Fin H) → Fin 3 → ℝ := fun p =>
    if hp : p ∈ S then u (Classical.choose (hex p hp)) else 0
  have hw (p : Fin 3 → Fin H) (hp : p ∈ S) : w p ∈ Icc (0 : Fin 3 → ℝ) 1 := by
    simp only [w, dite_eq_left hp]
    exact hu _ (Classical.choose_spec (hex p hp)).1
  have hwr (p : Fin 3 → Fin H) (hp : p ∈ S) (j : Fin 3) :
      |(p j : ℕ) - (H : ℝ) * w p j| ≤ 1 := by
    have hw := Classical.choose_spec (hex p hp)
    simpa only [w, dite_eq_left hp, hw.2] using hround _ hw.1 j
  have hwf (p : Fin 3 → Fin H) (hp : p ∈ S) : |f (w p)| ≤ E := by
    simpa only [w, dite_eq_left hp] using hfit _ (Classical.choose_spec (hex p hp)).1
  have hcover : E₀ ⊆ ⋃ p ∈ S, {ω | ω ∈ E₀ ∧ tag ω = p} := by
    intro ω hω
    refine mem_iUnion.mpr ⟨tag ω, mem_iUnion.mpr ⟨?_, hω, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω, hω, rfl⟩
  have hbound : ENNReal.ofReal (C * θ) ≤ ENNReal.ofReal (C / (H : ℝ) ^ 3 * S.card) := by
    calc
      _ ≤ μ E₀ := hmass
      _ ≤ μ (⋃ p ∈ S, {ω | ω ∈ E₀ ∧ tag ω = p}) := measure_mono hcover
      _ ≤ ∑ p ∈ S, μ {ω | ω ∈ E₀ ∧ tag ω = p} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ S, ENNReal.ofReal (C / (H : ℝ) ^ 3) := Finset.sum_le_sum (fun p _ => hcap p)
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
        simp [mul_comm]
  have hcount : C * θ ≤ C / (H : ℝ) ^ 3 * S.card :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound
  have hdensity : θ ≤ (S.card : ℝ) / (H : ℝ) ^ 3 := by
    apply (mul_le_mul_iff_right₀ hC).mp
    convert hcount using 1
    ring
  exact mesh_function_bound_of_witnesses hH S w f hE hL hdensity hw hwr hwf hLip hRemez

lemma absorb_mesh_norm_error {V E B R H : ℝ} (hV : 0 ≤ V) (hH : 0 < H)
    (hfine : 4 * B * R ≤ H) (hbound : V ≤ R * (E + 2 * (B * V) / H)) :
    V ≤ 2 * R * E := by
  have heq : (R * (E + 2 * (B * V) / H)) * H = R * E * H + 2 * B * R * V := by
    calc
      _ = R * ((E + 2 * (B * V) / H) * H) := by ring
      _ = R * (E * H + 2 * (B * V)) := by rw [add_mul, div_mul_cancel₀ _ hH.ne']
      _ = _ := by ring
  have hbH := mul_le_mul_of_nonneg_right hbound hH.le
  rw [heq] at hbH
  have hfV := mul_le_mul_of_nonneg_right hfine hV
  apply (mul_le_mul_iff_left₀ hH).mp
  nlinarith [hfV]

/-- If the Lipschitz constant is controlled by the function's cube norm,
finite-cell Remez yields norm control with no coefficient assumption. -/
lemma mesh_function_norm_from_event {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {H : ℕ} (hH : 0 < H) (E₀ : Set Ω)
    (tag : Ω → Fin 3 → Fin H) (u : Ω → Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ)
    {θ E B C R V : ℝ} (hθ : 0 < θ) (hE : 0 ≤ E) (hB : 0 ≤ B) (hC : 0 < C) (hV : 0 ≤ V)
    (hmass : ENNReal.ofReal (C * θ) ≤ μ E₀)
    (hcap : ∀ p, μ {ω | ω ∈ E₀ ∧ tag ω = p} ≤ ENNReal.ofReal (C / (H : ℝ) ^ 3))
    (hu : ∀ ω ∈ E₀, u ω ∈ Icc (0 : Fin 3 → ℝ) 1)
    (hround : ∀ ω ∈ E₀, ∀ j, |(tag ω j : ℕ) - (H : ℝ) * u ω j| ≤ 1)
    (hfit : ∀ ω ∈ E₀, |f (u ω)| ≤ E)
    (hupper : ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |f z| ≤ V)
    (hanchor : ∃ z ∈ Icc (0 : Fin 3 → ℝ) 1, |f z| = V)
    (hLip : ∀ x ∈ Icc (0 : Fin 3 → ℝ) 1, ∀ y ∈ Icc (0 : Fin 3 → ℝ) 1,
      ∀ δ : ℝ, 0 ≤ δ → (∀ j, |x j - y j| ≤ δ) → |f x - f y| ≤ (B * V) * δ)
    (hRemez : ∀ (U : Set (Fin 3 → ℝ)) (A : ℝ), 0 ≤ A →
      U ⊆ Icc (0 : Fin 3 → ℝ) 1 → ENNReal.ofReal θ ≤ volume U →
      (∀ z ∈ U, |f z| ≤ A) → ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |f z| ≤ R * A)
    (hfine : 4 * B * R ≤ (H : ℝ)) :
    ∀ z ∈ Icc (0 : Fin 3 → ℝ) 1, |f z| ≤ 2 * R * E := by
  obtain ⟨z₀, hz₀, hanchor⟩ := hanchor
  have hbound := mesh_function_bound_from_event μ hH E₀ tag u f hθ hE
    (mul_nonneg hB hV) hC hmass hcap hu hround hfit hLip hRemez
  have hnorm : V ≤ R * (E + 2 * (B * V) / (H : ℝ)) := by
    simpa only [hanchor] using hbound z₀ hz₀
  have hH' : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hfinal := absorb_mesh_norm_error hV hH' hfine hnorm
  exact fun z hz => (hupper z hz).trans hfinal

end Submission.Lib.K4FiniteCellNorm
