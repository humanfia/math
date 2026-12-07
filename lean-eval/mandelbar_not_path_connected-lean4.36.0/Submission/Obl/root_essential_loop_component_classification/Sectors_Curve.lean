import Submission.Port.RealIrreducible
import Submission.Obl.root_essential_loop_component_classification.Boettcher
import Submission.Obl.root_essential_loop_component_classification.Sectors_Winding
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

-- v4.36 port: noncomputable section
noncomputable section


/-!
# The sector curve (helper for `Sectors.lean`)

`rayPt b p α ρ` is the ray of angle `α` parametrized by potential (`p` for `ρ ≤ 0`);
`secCurve b p α β r` is the closed curve on `[0, 3]`: down the ray `α` from potential `r` to `p`,
up the ray `β`, then along the equipotential `r` from angle `β` back to `α`.
`secC` is its extension to `ℝ` by clamping.
-/

open Complex Filter Topology Set
open scoped ComplexConjugate

namespace Submission.Obl.root_essential_loop_component_classification.SectorsAux

open LeanEval.ComplexAnalysis

noncomputable section

variable {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}

/-- The ray of angle `α` parametrized by potential, extended by `p` for `ρ ≤ 0`. -/
def rayPt (b : OpenPartialHomeomorph ℂ ℂ) (p : ℂ) (α ρ : ℝ) : ℂ :=
  if 0 < ρ then Bpt b ρ α else p

/-- The closed ray of angle `α` with landing point `p` (the same set as `rayCl`). -/
def rayS (b : OpenPartialHomeomorph ℂ ℂ) (p : ℂ) (α : ℝ) : Set ℂ :=
  insert p {w | ∃ ρ : ℝ, 0 < ρ ∧ w = Bpt b ρ α}

/-- Points of potential `≥ r`. -/
def potGe (b : OpenPartialHomeomorph ℂ ℂ) (r : ℝ) : Set ℂ :=
  {w | ∃ ρ φ : ℝ, r ≤ ρ ∧ w = Bpt b ρ φ}

/-- The sector curve on `[0, 3]`. -/
def secCurve (b : OpenPartialHomeomorph ℂ ℂ) (p : ℂ) (α β r t : ℝ) : ℂ :=
  if t ≤ 1 then rayPt b p α (r * (1 - t))
  else if t ≤ 2 then rayPt b p β (r * (t - 1))
  else Bpt b r (β + (t - 2) * (α - β))

/-- Clamping to `[0, 3]`. -/
def clamp3 (t : ℝ) : ℝ := max 0 (min 3 t)

/-- The sector curve, extended to `ℝ` by clamping. -/
def secC (b : OpenPartialHomeomorph ℂ ℂ) (p : ℂ) (α β r t : ℝ) : ℂ :=
  secCurve b p α β r (clamp3 t)

/-- A radius larger than the potential of `w`. -/
def rad (b : OpenPartialHomeomorph ℂ ℂ) (w : ℂ) : ℝ := max (Real.log ‖b w‖) 0 + 1

/-! ### Elementary facts -/

theorem clamp3_mem (t : ℝ) : clamp3 t ∈ Icc (0 : ℝ) 3 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clamp3_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 3) : clamp3 t = t := by
  unfold clamp3; rw [min_eq_right ht.2, max_eq_right ht.1]

theorem continuous_clamp3 : Continuous clamp3 :=
  continuous_const.max (continuous_const.min continuous_id)

theorem rad_pos (b : OpenPartialHomeomorph ℂ ℂ) (w : ℂ) : 0 < rad b w := by
  unfold rad; have := le_max_right (Real.log ‖b w‖) 0; linarith

theorem int_eq_zero_of_abs_lt_one {n : ℤ} (h1 : (-1 : ℝ) < n) (h2 : (n : ℝ) < 1) : n = 0 := by
  have a : -1 < n := by exact_mod_cast h1
  have b : n < 1 := by exact_mod_cast h2
  omega

theorem rayPt_mem_rayS (b : OpenPartialHomeomorph ℂ ℂ) (p : ℂ) (α ρ : ℝ) :
    rayPt b p α ρ ∈ rayS b p α := by
  unfold rayPt rayS
  split_ifs with h
  · exact mem_insert_of_mem _ ⟨ρ, h, rfl⟩
  · exact mem_insert _ _

theorem rayPt_of_pos {p : ℂ} {α ρ : ℝ} (h : 0 < ρ) : rayPt b p α ρ = Bpt b ρ α := by
  simp [rayPt, h]

theorem rayPt_of_nonpos {p : ℂ} {α ρ : ℝ} (h : ρ ≤ 0) : rayPt b p α ρ = p := by
  simp [rayPt, not_lt.mpr h]

theorem rayPt_add_int (p : ℂ) (α : ℝ) (n : ℤ) : rayPt b p (α + n) = rayPt b p α := by
  funext ρ; unfold rayPt; split_ifs
  · exact Bpt_add_int ρ α n
  · rfl

theorem rayS_add_int (p : ℂ) (α : ℝ) (n : ℤ) : rayS b p (α + n) = rayS b p α := by
  unfold rayS; simp_rw [Bpt_add_int]

theorem Bpt_mem_potGe {r ρ : ℝ} (h : r ≤ ρ) (φ : ℝ) : Bpt b ρ φ ∈ potGe b r :=
  ⟨ρ, φ, h, rfl⟩

theorem potGe_mono {r r' : ℝ} (h : r ≤ r') : potGe b r' ⊆ potGe b r := by
  rintro w ⟨ρ, φ, hρ, rfl⟩; exact ⟨ρ, φ, h.trans hρ, rfl⟩

theorem norm_exp_pot (ρ φ : ℝ) :
    ‖Complex.exp ((ρ : ℂ) + 2 * (Real.pi : ℂ) * I * (φ : ℂ))‖ = Real.exp ρ := by
  rw [Complex.norm_exp]; congr 1; simp

theorem log_norm_b_Bpt (hB : BoettcherHyp c b) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) :
    Real.log ‖b (Bpt b ρ φ)‖ = ρ := by
  rw [b_Bpt hB hρ, norm_exp_pot, Real.log_exp]

theorem lt_rad_Bpt (hB : BoettcherHyp c b) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) :
    ρ < rad b (Bpt b ρ φ) := by
  unfold rad; rw [log_norm_b_Bpt hB hρ]; have := le_max_left ρ 0; linarith

theorem not_mem_potGe_rad (hB : BoettcherHyp c b) (w : ℂ) : w ∉ potGe b (rad b w) := by
  rintro ⟨ρ, φ, hρ, rfl⟩
  have := lt_rad_Bpt hB (lt_of_lt_of_le (rad_pos b _) hρ) φ
  linarith

theorem not_mem_potGe_of_lt (hB : BoettcherHyp c b) {ρ r : ℝ} (hρ : 0 < ρ) (h : ρ < r)
    (φ : ℝ) : Bpt b ρ φ ∉ potGe b r := by
  rintro ⟨ρ', φ', hρ', he⟩
  have := (Bpt_inj hB hρ (by linarith) he).1
  linarith

theorem Bpt_ne_of_mem_Kset (hB : BoettcherHyp c b) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) {p : ℂ}
    (hp : p ∈ Kset c) : Bpt b ρ φ ≠ p := fun h => Bpt_not_mem_Kset hB hρ φ (h ▸ hp)

/-! ### Continuity -/

theorem continuous_Bpt_angle (hB : BoettcherHyp c b) {r : ℝ} (hr : 0 < r) :
    Continuous (fun φ : ℝ => Bpt b r φ) := by
  have h1 : Continuous (fun φ : ℝ => ((r, φ) : ℝ × ℝ)) := continuous_const.prodMk continuous_id
  have h2 : ∀ φ : ℝ, ((r, φ) : ℝ × ℝ) ∈ {q : ℝ × ℝ | 0 < q.1} := fun _ => hr
  have h3 := (continuousOn_Bpt hB).comp_continuous h1 h2
  exact h3

theorem continuousAt_Bpt_pot (hB : BoettcherHyp c b) {ρ : ℝ} (hρ : 0 < ρ) (φ : ℝ) :
    ContinuousAt (fun ρ' : ℝ => Bpt b ρ' φ) ρ := by
  have h1 : ContinuousAt (fun q : ℝ × ℝ => Bpt b q.1 q.2) (ρ, φ) :=
    (continuousOn_Bpt hB).continuousAt
      ((isOpen_lt continuous_const continuous_fst).mem_nhds (by simpa using hρ))
  exact h1.comp (f := fun ρ' : ℝ => (ρ', φ)) (continuousAt_id.prodMk continuousAt_const)

theorem continuous_rayPt (hB : BoettcherHyp c b) {p : ℂ} {α : ℝ} (hα : RayLands b α p) :
    Continuous (rayPt b p α) := by
  rw [continuous_iff_continuousAt]
  intro ρ
  rcases lt_trichotomy ρ 0 with h | rfl | h
  · have : (fun _ : ℝ => p) =ᶠ[𝓝 ρ] rayPt b p α := by
      filter_upwards [Iio_mem_nhds h] with x hx
      rw [rayPt_of_nonpos (le_of_lt hx)]
    exact continuousAt_const.congr this
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · exact continuousWithinAt_const.congr (fun x hx => rayPt_of_nonpos hx)
        (rayPt_of_nonpos le_rfl)
    · rw [← continuousWithinAt_Ioi_iff_Ici]
      unfold ContinuousWithinAt
      rw [rayPt_of_nonpos le_rfl]
      refine Filter.Tendsto.congr' ?_ hα
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [rayPt_of_pos hx]
  · have : (fun x => Bpt b x α) =ᶠ[𝓝 ρ] rayPt b p α := by
      filter_upwards [Ioi_mem_nhds h] with x hx
      rw [rayPt_of_pos hx]
    exact (continuousAt_Bpt_pot hB h α).congr this

theorem continuous_secCurve (hB : BoettcherHyp c b) {p : ℂ} {α β r : ℝ} (hα : RayLands b α p)
    (hβ : RayLands b β p) (hr : 0 < r) : Continuous (secCurve b p α β r) := by
  have hA := continuous_rayPt hB hα
  have hB' := continuous_rayPt hB hβ
  have hE := continuous_Bpt_angle hB hr
  unfold secCurve
  refine Continuous.if_le (hA.comp (continuous_const.mul (continuous_const.sub continuous_id)))
    (Continuous.if_le (hB'.comp (continuous_const.mul (continuous_id.sub continuous_const)))
      (hE.comp (continuous_const.add ((continuous_id.sub continuous_const).mul continuous_const)))
      continuous_id continuous_const ?_) continuous_id continuous_const ?_
  · intro t ht
    try simp only [Function.comp_apply, id_eq] at ht ⊢
    rw [ht, rayPt_of_pos (by linarith)]
    congr 1 <;> ring
  · intro t ht
    try simp only [Function.comp_apply, id_eq] at ht ⊢
    rw [ht, if_pos (by norm_num), rayPt_of_nonpos (by norm_num), rayPt_of_nonpos (by norm_num)]

theorem continuous_secC (hB : BoettcherHyp c b) {p : ℂ} {α β r : ℝ} (hα : RayLands b α p)
    (hβ : RayLands b β p) (hr : 0 < r) : Continuous (secC b p α β r) :=
  (continuous_secCurve hB hα hβ hr).comp continuous_clamp3

/-! ### The points of the sector curve -/

theorem secCurve_mem {p : ℂ} {α β r : ℝ} (t : ℝ) :
    secCurve b p α β r t ∈ rayS b p α ∪ rayS b p β ∪ potGe b r := by
  unfold secCurve
  split_ifs
  · exact Or.inl (Or.inl (rayPt_mem_rayS _ _ _ _))
  · exact Or.inl (Or.inr (rayPt_mem_rayS _ _ _ _))
  · exact Or.inr (Bpt_mem_potGe le_rfl _)

theorem secC_ne {p : ℂ} {α β r : ℝ} {w : ℂ} (hw : w ∉ rayS b p α ∪ rayS b p β)
    (hwP : w ∉ potGe b r) (t : ℝ) : secC b p α β r t - w ≠ 0 := by
  rw [sub_ne_zero]
  intro h
  rcases secCurve_mem (b := b) (p := p) (α := α) (β := β) (r := r) (clamp3 t) with h1 | h1
  · exact hw (by rw [← h]; exact h1)
  · exact hwP (by rw [← h]; exact h1)

theorem secCurve_cases {p : ℂ} {α β r : ℝ} (hr : 0 < r) (hαβ : α ≤ β) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 3) :
    secCurve b p α β r t = p ∨
      (∃ ρ, 0 < ρ ∧ ρ ≤ r ∧ (secCurve b p α β r t = Bpt b ρ α ∨
        secCurve b p α β r t = Bpt b ρ β)) ∨
      ∃ φ, α ≤ φ ∧ φ ≤ β ∧ secCurve b p α β r t = Bpt b r φ := by
  unfold secCurve
  split_ifs with h1 h2
  · unfold rayPt; split_ifs with h3
    · refine Or.inr (Or.inl ⟨r * (1 - t), h3, ?_, Or.inl rfl⟩)
      nlinarith [ht.1]
    · exact Or.inl rfl
  · unfold rayPt; split_ifs with h3
    · refine Or.inr (Or.inl ⟨r * (t - 1), h3, ?_, Or.inr rfl⟩)
      nlinarith
    · exact Or.inl rfl
  · refine Or.inr (Or.inr ⟨β + (t - 2) * (α - β), ?_, ?_, rfl⟩)
    · nlinarith [ht.2]
    · nlinarith

theorem secC_cases {p : ℂ} {α β r : ℝ} (hr : 0 < r) (hαβ : α ≤ β) (t : ℝ) :
    secC b p α β r t = p ∨
      (∃ ρ, 0 < ρ ∧ ρ ≤ r ∧ (secC b p α β r t = Bpt b ρ α ∨ secC b p α β r t = Bpt b ρ β)) ∨
      ∃ φ, α ≤ φ ∧ φ ≤ β ∧ secC b p α β r t = Bpt b r φ :=
  secCurve_cases hr hαβ (clamp3_mem t)

theorem range_secC {p : ℂ} {α β r : ℝ} :
    range (secC b p α β r) = secCurve b p α β r '' Icc 0 3 := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨clamp3 t, clamp3_mem t, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, by simp [secC, clamp3_of_mem ht]⟩

theorem isCompact_range_secC (hB : BoettcherHyp c b) {p : ℂ} {α β r : ℝ} (hα : RayLands b α p)
    (hβ : RayLands b β p) (hr : 0 < r) : IsCompact (range (secC b p α β r)) := by
  rw [range_secC]
  exact isCompact_Icc.image (continuous_secCurve hB hα hβ hr)

theorem secC_zero_eq_three {p : ℂ} {α β r : ℝ} (hr : 0 < r) :
    secC b p α β r 0 = secC b p α β r 3 := by
  simp only [secC, clamp3, secCurve]
  norm_num
  rw [rayPt_of_pos (by linarith)]

theorem Bpt_mem_range_secC_α {p : ℂ} {α β r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hρr : ρ ≤ r) :
    Bpt b ρ α ∈ range (secC b p α β r) := by
  refine ⟨1 - ρ / r, ?_⟩
  have h1 : ρ / r ≤ 1 := (div_le_one hr).mpr hρr
  have h2 : 0 < ρ / r := div_pos hρ hr
  have hm : (1 - ρ / r) ∈ Icc (0 : ℝ) 3 := ⟨by linarith, by linarith⟩
  simp only [secC, clamp3_of_mem hm, secCurve, if_pos (by linarith : 1 - ρ / r ≤ 1)]
  rw [rayPt_of_pos (by field_simp; linarith)]
  congr 1; field_simp; ring

theorem Bpt_mem_range_secC_β {p : ℂ} {α β r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (hρr : ρ ≤ r) :
    Bpt b ρ β ∈ range (secC b p α β r) := by
  refine ⟨1 + ρ / r, ?_⟩
  have h1 : ρ / r ≤ 1 := (div_le_one hr).mpr hρr
  have h2 : 0 < ρ / r := div_pos hρ hr
  have hm : (1 + ρ / r) ∈ Icc (0 : ℝ) 3 := ⟨by linarith, by linarith⟩
  simp only [secC, clamp3_of_mem hm, secCurve, if_neg (by linarith : ¬ 1 + ρ / r ≤ 1),
    if_pos (by linarith : 1 + ρ / r ≤ 2)]
  rw [rayPt_of_pos (by field_simp; linarith)]
  congr 1; field_simp; ring

end

end Submission.Obl.root_essential_loop_component_classification.SectorsAux
