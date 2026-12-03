import Mathlib

namespace Submission.Obl.br3_inward_smooth_realization_of_averaged_trace

open Set Filter Topology

abbrev Space (n : ℕ) := Fin (n + 1) → ℝ

/-- The finite polyhedral cone in the frozen statement. -/
def cone {n : ℕ} (c : Fin n → ℝ) (E : Finset (Fin n × Fin n)) : Set (Space n) :=
  {z | ∀ j k : Fin n, (j, k) ∈ E →
    z k.castSucc - z j.castSucc ≤ (c k - c j) * z (Fin.last n)}

/-- The characteristic plane is contained in the lineality space of the cone. -/
def plane {n : ℕ} (c : Fin n → ℝ) (q : ℝ × ℝ) : Space n :=
  Fin.snoc (fun j => q.1 + c j * q.2) q.2

theorem plane_castSucc {n : ℕ} (c : Fin n → ℝ) (q : ℝ × ℝ) (j : Fin n) :
    plane c q j.castSucc = q.1 + c j * q.2 := by
  simp [plane]

theorem plane_last {n : ℕ} (c : Fin n → ℝ) (q : ℝ × ℝ) :
    plane c q (Fin.last n) = q.2 := by
  simp [plane]

theorem continuous_plane {n : ℕ} (c : Fin n → ℝ) : Continuous (plane c) := by
  apply continuous_pi
  intro j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simpa only [plane_last] using continuous_snd
  · simp only [plane_castSucc]
    fun_prop

theorem zero_mem_cone {n : ℕ} (c : Fin n → ℝ) (E : Finset (Fin n × Fin n)) :
    (0 : Space n) ∈ cone c E := by
  simp [cone]

theorem isClosed_cone {n : ℕ} (c : Fin n → ℝ) (E : Finset (Fin n × Fin n)) :
    IsClosed (cone c E) := by
  simp only [cone, ofPred_forall]
  apply isClosed_iInter
  intro j
  apply isClosed_iInter
  intro k
  apply isClosed_iInter
  intro _
  exact isClosed_le (by fun_prop) (by fun_prop)

theorem convex_cone {n : ℕ} (c : Fin n → ℝ) (E : Finset (Fin n × Fin n)) :
    Convex ℝ (cone c E) := by
  intro x hx y hy a b ha hb hab j k hjk
  have h := add_le_add (mul_le_mul_of_nonneg_left (hx j k hjk) ha)
    (mul_le_mul_of_nonneg_left (hy j k hjk) hb)
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    (show a * x k.castSucc + b * y k.castSucc -
        (a * x j.castSucc + b * y j.castSucc) ≤
        (c k - c j) * (a * x (Fin.last n) + b * y (Fin.last n)) by nlinarith [h])

theorem add_mem_cone {n : ℕ} {c : Fin n → ℝ} {E : Finset (Fin n × Fin n)}
    {x y : Space n} (hx : x ∈ cone c E) (hy : y ∈ cone c E) :
    x + y ∈ cone c E := by
  intro j k hjk
  have hx' := hx j k hjk
  have hy' := hy j k hjk
  simp only [Pi.add_apply]
  nlinarith

theorem smul_mem_cone {n : ℕ} {c : Fin n → ℝ} {E : Finset (Fin n × Fin n)}
    {x : Space n} {a : ℝ} (hx : x ∈ cone c E) (ha : 0 ≤ a) :
    a • x ∈ cone c E := by
  intro j k hjk
  have h := mul_le_mul_of_nonneg_left (hx j k hjk) ha
  simp only [Pi.smul_apply, smul_eq_mul]
  nlinarith [h]

theorem add_plane_mem_cone_iff {n : ℕ} (c : Fin n → ℝ)
    (E : Finset (Fin n × Fin n)) (z : Space n) (q : ℝ × ℝ) :
    z + plane c q ∈ cone c E ↔ z ∈ cone c E := by
  constructor <;> intro h j k hjk <;> have h' := h j k hjk
  all_goals
    simp only [Pi.add_apply, plane_castSucc, plane_last] at *
    nlinarith

theorem strict_mem_interior_cone {n : ℕ} {c : Fin n → ℝ}
    {E : Finset (Fin n × Fin n)} {z : Space n}
    (hz : ∀ j k : Fin n, (j, k) ∈ E →
      z k.castSucc - z j.castSucc < (c k - c j) * z (Fin.last n)) :
    z ∈ interior (cone c E) := by
  let S : Set (Space n) := {x | ∀ j k : Fin n, (j, k) ∈ E →
    x k.castSucc - x j.castSucc < (c k - c j) * x (Fin.last n)}
  have hS : IsOpen S := by
    simp only [S, ofPred_forall]
    apply isOpen_iInter_of_finite
    intro j
    apply isOpen_iInter_of_finite
    intro k
    apply isOpen_iInter_of_finite
    intro _
    exact isOpen_lt (by fun_prop) (by fun_prop)
  exact mem_interior.mpr ⟨S, (fun x hx j k hjk => (hx j k hjk).le), hS, hz⟩

theorem label_mem_interior_cone {n : ℕ} (c : Fin n → ℝ) (hc : StrictMono c)
    (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2) :
    Pi.single (Fin.last n) (1 : ℝ) ∈ interior (cone c E) := by
  apply strict_mem_interior_cone
  intro j k hjk
  have hck : 0 < c k - c j := sub_pos.mpr (hc (hE (j, k) hjk))
  simpa only [Pi.single_eq_of_ne (Fin.castSucc_ne_last k),
    Pi.single_eq_of_ne (Fin.castSucc_ne_last j), Pi.single_eq_same,
    sub_self, mul_one] using hck

theorem data_mem_interior_cone {n : ℕ} (c : Fin n → ℝ) (hc : StrictMono c)
    (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2) :
    Fin.snoc (fun j => -c j) (0 : ℝ) ∈ interior (cone c E) := by
  apply strict_mem_interior_cone
  intro j k hjk
  have hck := hc (hE (j, k) hjk)
  simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_zero]
  linarith

theorem closure_interior_cone {n : ℕ} (c : Fin n → ℝ) (hc : StrictMono c)
    (E : Finset (Fin n × Fin n)) (hE : ∀ e ∈ E, e.1 < e.2) :
    closure (interior (cone c E)) = cone c E := by
  rw [(convex_cone c E).closure_interior_eq_closure_of_nonempty_interior
    ⟨_, label_mem_interior_cone c hc E hE⟩, (isClosed_cone c E).closure_eq]

end Submission.Obl.br3_inward_smooth_realization_of_averaged_trace
