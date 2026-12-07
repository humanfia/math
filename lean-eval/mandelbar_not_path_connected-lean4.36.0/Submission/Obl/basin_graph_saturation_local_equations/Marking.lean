import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Obl.normalized_fatou_coordinates_five.Main
import Submission.Obl.characteristic_basin_antiquadratic_cover
import Submission.Obl.marked_parabolic_fatou_reflection
import Submission.Obl.parabolic_boundary_conjugacy_germs.Dynamics
import Submission.Obl.symmetric_basin_petal_gluing

/-!
# The basin reflection fixes the critical values

`ι = conj ∘ E` is an antiholomorphic involution of the characteristic basin `U` commuting with
`F = f^10 = T ∘ T`, `T = f^5`. The Riemann-map model of `T : U → U` (accepted o041,
`b (T w) = conj (a w) ^ 2`, `b c = 0`) shows that `c` is the only point of `U` with at most two
`F`-preimages in `U`, and that `T c` is the only other point with at most three. Since `ι`
permutes `F`-fibres, it fixes `c` and `T c`, hence every `T^[n] c`. This is the marking
hypothesis of accepted o021, whose symmetric petal chart then shows that `ι` commutes with `T`
near the parabolic point.
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

section Counting

/-- The model of the first antiholomorphic return on the basin: in the Riemann maps `a`, `b`
of `U`, the map `T` is `w ↦ conj (a w) ^ 2`, and `b` sends the marked point `v` to `0`. -/
structure SqModel (T : ℂ → ℂ) (U : Set ℂ) (v : ℂ) (a b : OpenPartialHomeomorph ℂ ℂ) :
    Prop where
  a_source : a.source = U
  a_target : a.target = ball (0 : ℂ) 1
  b_source : b.source = U
  b_target : b.target = ball (0 : ℂ) 1
  b_v : b v = 0
  maps : MapsTo T U U
  eq : ∀ w ∈ U, b (T w) = conj (a w) ^ 2

variable {T : ℂ → ℂ} {U : Set ℂ} {v : ℂ} {a b : OpenPartialHomeomorph ℂ ℂ}

lemma exists_sq_eq_of_norm_lt_one {β : ℂ} (hβ : ‖β‖ < 1) :
    ∃ s : ℂ, s ^ 2 = β ∧ ‖s‖ < 1 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq β (by norm_num : 0 < 2)
  refine ⟨s, hs, ?_⟩
  have h2 : ‖s‖ ^ 2 < 1 := by rw [← norm_pow, hs]; exact hβ
  nlinarith [norm_nonneg s]

lemma SqModel.norm_b_lt (h : SqModel T U v a b) {y : ℂ} (hy : y ∈ U) : ‖b y‖ < 1 := by
  have : b y ∈ b.target := b.map_source (by rw [h.b_source]; exact hy)
  rw [h.b_target, mem_ball_zero_iff] at this
  exact this

lemma SqModel.symm_mem (h : SqModel T U v a b) {s : ℂ} (hs : ‖s‖ < 1) : a.symm s ∈ U := by
  rw [← h.a_source]
  exact a.map_target (by rw [h.a_target, mem_ball_zero_iff]; exact hs)

lemma SqModel.apply_symm (h : SqModel T U v a b) {s : ℂ} (hs : ‖s‖ < 1) : a (a.symm s) = s :=
  a.right_inv (by rw [h.a_target, mem_ball_zero_iff]; exact hs)

lemma SqModel.symm_apply (h : SqModel T U v a b) {w : ℂ} (hw : w ∈ U) : a.symm (a w) = w :=
  a.left_inv (by rw [h.a_source]; exact hw)

lemma SqModel.apply_eq_iff (h : SqModel T U v a b) {y w : ℂ} (hy : y ∈ U) (hw : w ∈ U) :
    T w = y ↔ a w ^ 2 = conj (b y) := by
  constructor
  · rintro rfl
    rw [h.eq w hw, map_pow, Complex.conj_conj]
  · intro hsq
    have h1 : b (T w) = b y := by
      rw [h.eq w hw, ← Complex.conj_conj (b y), ← hsq, map_pow]
    exact b.injOn (by rw [h.b_source]; exact h.maps hw) (by rw [h.b_source]; exact hy) h1

/-- Every point of `U` has a `T`-preimage in `U`, and all of them come from one square root. -/
lemma SqModel.preimages (h : SqModel T U v a b) {y : ℂ} (hy : y ∈ U) :
    ∃ s : ℂ, ‖s‖ < 1 ∧ s ^ 2 = conj (b y) ∧ a.symm s ∈ U ∧ a.symm (-s) ∈ U ∧
      T (a.symm s) = y ∧ T (a.symm (-s)) = y ∧
      ∀ w ∈ U, T w = y → w = a.symm s ∨ w = a.symm (-s) := by
  have hβ : ‖conj (b y)‖ < 1 := by rw [Complex.norm_conj]; exact h.norm_b_lt hy
  obtain ⟨s, hs2, hs1⟩ := exists_sq_eq_of_norm_lt_one hβ
  have hs1' : ‖-s‖ < 1 := by rw [norm_neg]; exact hs1
  refine ⟨s, hs1, hs2, h.symm_mem hs1, h.symm_mem hs1', ?_, ?_, ?_⟩
  · rw [h.apply_eq_iff hy (h.symm_mem hs1), h.apply_symm hs1, hs2]
  · rw [h.apply_eq_iff hy (h.symm_mem hs1'), h.apply_symm hs1', neg_sq, hs2]
  · intro w hw hTw
    have hsq := (h.apply_eq_iff hy hw).1 hTw
    rw [← hs2] at hsq
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h1 | h1
    · left; rw [← h1, h.symm_apply hw]
    · right; rw [← h1, h.symm_apply hw]

/-- The marked point has the single preimage `a.symm 0`. -/
lemma SqModel.preimage_v (h : SqModel T U v a b) {w : ℂ} (hw : w ∈ U) (hv : v ∈ U)
    (hTw : T w = v) : w = a.symm 0 := by
  have hsq := (h.apply_eq_iff hv hw).1 hTw
  rw [h.b_v, map_zero] at hsq
  have : a w = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 hsq
  rw [← this, h.symm_apply hw]

/-- Points other than the marked one have two distinct preimages. -/
lemma SqModel.two_preimages (h : SqModel T U v a b) {y : ℂ} (hy : y ∈ U) (hv : v ∈ U)
    (hyv : y ≠ v) : ∃ p₁ ∈ U, ∃ p₂ ∈ U, p₁ ≠ p₂ ∧ T p₁ = y ∧ T p₂ = y := by
  obtain ⟨s, hs1, hs2, hm1, hm2, hT1, hT2, -⟩ := h.preimages hy
  refine ⟨_, hm1, _, hm2, ?_, hT1, hT2⟩
  intro heq
  have hs : s = -s := by
    have := congrArg a heq
    rwa [h.apply_symm hs1, h.apply_symm (by rwa [norm_neg])] at this
  have hs0 : s = 0 := by linear_combination hs / 2
  apply hyv
  have hb : b y = 0 := by
    rw [hs0] at hs2
    have : conj (b y) = 0 := by rw [← hs2]; ring
    simpa using this
  exact b.injOn (by rw [h.b_source]; exact hy) (by rw [h.b_source]; exact hv)
    (hb.trans h.b_v.symm)

lemma pigeon_three {w₁ w₂ u₁ u₂ u₃ : ℂ} (h₁ : u₁ = w₁ ∨ u₁ = w₂) (h₂ : u₂ = w₁ ∨ u₂ = w₂)
    (h₃ : u₃ = w₁ ∨ u₃ = w₂) (h₁₂ : u₁ ≠ u₂) (h₁₃ : u₁ ≠ u₃) (h₂₃ : u₂ ≠ u₃) : False := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;>
    simp_all

lemma pigeon_four {w₁ w₂ w₃ u₁ u₂ u₃ u₄ : ℂ} (h₁ : u₁ = w₁ ∨ u₁ = w₂ ∨ u₁ = w₃)
    (h₂ : u₂ = w₁ ∨ u₂ = w₂ ∨ u₂ = w₃) (h₃ : u₃ = w₁ ∨ u₃ = w₂ ∨ u₃ = w₃)
    (h₄ : u₄ = w₁ ∨ u₄ = w₂ ∨ u₄ = w₃) (h₁₂ : u₁ ≠ u₂) (h₁₃ : u₁ ≠ u₃) (h₁₄ : u₁ ≠ u₄)
    (h₂₃ : u₂ ≠ u₃) (h₂₄ : u₂ ≠ u₄) (h₃₄ : u₃ ≠ u₄) : False := by
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
    rcases h₃ with rfl | rfl | rfl <;> rcases h₄ with rfl | rfl | rfl <;> simp_all

/-- `F = T ∘ T` has at most two preimages of the marked point in `U`. -/
lemma SqModel.atMost_two (h : SqModel T U v a b) (hv : v ∈ U) :
    ∃ w₁ w₂ : ℂ, ∀ w ∈ U, T (T w) = v → w = w₁ ∨ w = w₂ := by
  have h0 : a.symm 0 ∈ U := h.symm_mem (by simp)
  obtain ⟨s, -, -, -, -, -, -, hall⟩ := h.preimages h0
  refine ⟨a.symm s, a.symm (-s), fun w hw hTw => hall w hw ?_⟩
  exact h.preimage_v (h.maps hw) hv hTw

/-- Every other point of `U` has at least three distinct `F`-preimages in `U`. -/
lemma SqModel.three_preimages (h : SqModel T U v a b) (hv : v ∈ U) {y : ℂ} (hy : y ∈ U)
    (hyv : y ≠ v) : ∃ u₁ ∈ U, ∃ u₂ ∈ U, ∃ u₃ ∈ U, T (T u₁) = y ∧ T (T u₂) = y ∧ T (T u₃) = y ∧
      u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by
  obtain ⟨p₁, hp₁, p₂, hp₂, hne, hT₁, hT₂⟩ := h.two_preimages hy hv hyv
  -- pick `q ≠ v` among the two preimages, `q'` the other one
  obtain ⟨q, hq, q', hq', hqv, hqq', hTq, hTq'⟩ : ∃ q ∈ U, ∃ q' ∈ U, q ≠ v ∧ q ≠ q' ∧
      T q = y ∧ T q' = y := by
    by_cases h1 : p₁ = v
    · exact ⟨p₂, hp₂, p₁, hp₁, fun h2 => hne (h1.trans h2.symm), hne.symm, hT₂, hT₁⟩
    · exact ⟨p₁, hp₁, p₂, hp₂, h1, hne, hT₁, hT₂⟩
  obtain ⟨r₁, hr₁, r₂, hr₂, hrne, hTr₁, hTr₂⟩ := h.two_preimages hq hv hqv
  obtain ⟨s, -, -, hm, -, hTs, -, -⟩ := h.preimages hq'
  refine ⟨r₁, hr₁, r₂, hr₂, _, hm, by rw [hTr₁, hTq], by rw [hTr₂, hTq], by rw [hTs, hTq'],
    hrne, ?_, ?_⟩
  · intro he; apply hqq'; rw [← hTr₁, he, hTs]
  · intro he; apply hqq'; rw [← hTr₂, he, hTs]

/-- `F` has at most three preimages of `T v` in `U`. -/
lemma SqModel.atMost_three (h : SqModel T U v a b) (hv : v ∈ U) :
    ∃ w₁ w₂ w₃ : ℂ, ∀ w ∈ U, T (T w) = T v → w = w₁ ∨ w = w₂ ∨ w = w₃ := by
  have hTv : T v ∈ U := h.maps hv
  obtain ⟨s, hs1, -, hm1, hm2, -, -, hall⟩ := h.preimages hTv
  have hvmem := hall v hv rfl
  obtain ⟨t₁, -, -, -, -, -, -, hall₁⟩ := h.preimages hm1
  obtain ⟨t₂, -, -, -, -, -, -, hall₂⟩ := h.preimages hm2
  rcases hvmem with hv1 | hv2
  · refine ⟨a.symm 0, a.symm t₂, a.symm (-t₂), fun w hw hTw => ?_⟩
    rcases hall (T w) (h.maps hw) hTw with h1 | h2
    · left; exact h.preimage_v hw hv (h1.trans hv1.symm)
    · right; exact hall₂ w hw h2
  · refine ⟨a.symm t₁, a.symm (-t₁), a.symm 0, fun w hw hTw => ?_⟩
    rcases hall (T w) (h.maps hw) hTw with h1 | h2
    · rcases hall₁ w hw h1 with h3 | h3
      · left; exact h3
      · right; left; exact h3
    · right; right; exact h.preimage_v hw hv (h2.trans hv2.symm)

/-- Points other than `v` and `T v` have four distinct `F`-preimages in `U`. -/
lemma SqModel.four_preimages (h : SqModel T U v a b) (hv : v ∈ U) {y : ℂ} (hy : y ∈ U)
    (hyv : y ≠ v) (hyTv : y ≠ T v) :
    ∃ u₁ ∈ U, ∃ u₂ ∈ U, ∃ u₃ ∈ U, ∃ u₄ ∈ U, T (T u₁) = y ∧ T (T u₂) = y ∧ T (T u₃) = y ∧
      T (T u₄) = y ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₁ ≠ u₄ ∧ u₂ ≠ u₃ ∧ u₂ ≠ u₄ ∧ u₃ ≠ u₄ := by
  obtain ⟨p₁, hp₁, p₂, hp₂, hne, hT₁, hT₂⟩ := h.two_preimages hy hv hyv
  have hp₁v : p₁ ≠ v := fun he => hyTv (by rw [← hT₁, he])
  have hp₂v : p₂ ≠ v := fun he => hyTv (by rw [← hT₂, he])
  obtain ⟨r₁, hr₁, r₂, hr₂, hr12, hTr₁, hTr₂⟩ := h.two_preimages hp₁ hv hp₁v
  obtain ⟨r₃, hr₃, r₄, hr₄, hr34, hTr₃, hTr₄⟩ := h.two_preimages hp₂ hv hp₂v
  refine ⟨r₁, hr₁, r₂, hr₂, r₃, hr₃, r₄, hr₄, by rw [hTr₁, hT₁], by rw [hTr₂, hT₁],
    by rw [hTr₃, hT₂], by rw [hTr₄, hT₂], hr12, ?_, ?_, ?_, ?_, hr34⟩
  · intro he; apply hne; rw [← hTr₁, he, hTr₃]
  · intro he; apply hne; rw [← hTr₁, he, hTr₄]
  · intro he; apply hne; rw [← hTr₂, he, hTr₃]
  · intro he; apply hne; rw [← hTr₂, he, hTr₄]

/-- **An involution of `U` commuting with `T ∘ T` fixes `v` and `T v`.** -/
theorem SqModel.involution_fixes (h : SqModel T U v a b) (hv : v ∈ U) (hTv : T v ≠ v)
    {ι : ℂ → ℂ} (hιU : MapsTo ι U U) (hιι : ∀ w ∈ U, ι (ι w) = w)
    (hιF : ∀ w ∈ U, ι (T (T w)) = T (T (ι w))) : ι v = v ∧ ι (T v) = T v := by
  -- fibres of `ι y` are the `ι`-images of fibres of `y`
  have hfib : ∀ y ∈ U, ∀ w ∈ U, T (T w) = ι y → T (T (ι w)) = y := by
    intro y hy w hw hwy
    rw [← hιF w hw, hwy, hιι y hy]
  have hιv : ι v = v := by
    by_contra hne
    obtain ⟨w₁, w₂, hw⟩ := h.atMost_two hv
    obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, h1, h2, h3, h12, h13, h23⟩ :=
      h.three_preimages hv (hιU hv) hne
    have key : ∀ u ∈ U, T (T u) = ι v → u = ι w₁ ∨ u = ι w₂ := by
      intro u hu hTu
      rcases hw (ι u) (hιU hu) (hfib v hv u hu hTu) with e | e
      · left; rw [← e, hιι u hu]
      · right; rw [← e, hιι u hu]
    exact pigeon_three (key u₁ hu₁ h1) (key u₂ hu₂ h2) (key u₃ hu₃ h3) h12 h13 h23
  refine ⟨hιv, ?_⟩
  have hTvU : T v ∈ U := h.maps hv
  by_contra hne
  have hne' : ι (T v) ≠ v := by
    intro he
    apply hTv
    rw [← hιι (T v) hTvU, he, hιv]
  obtain ⟨w₁, w₂, w₃, hw⟩ := h.atMost_three hv
  obtain ⟨u₁, hu₁, u₂, hu₂, u₃, hu₃, u₄, hu₄, h1, h2, h3, h4, h12, h13, h14, h23, h24, h34⟩ :=
    h.four_preimages hv (hιU hTvU) hne' hne
  have key : ∀ u ∈ U, T (T u) = ι (T v) → u = ι w₁ ∨ u = ι w₂ ∨ u = ι w₃ := by
    intro u hu hTu
    rcases hw (ι u) (hιU hu) (hfib (T v) hTvU u hu hTu) with e | e | e
    · left; rw [← e, hιι u hu]
    · right; left; rw [← e, hιι u hu]
    · right; right; rw [← e, hιι u hu]
  exact pigeon_four (key u₁ hu₁ h1) (key u₂ hu₂ h2) (key u₃ hu₃ h3) (key u₄ hu₄ h4)
    h12 h13 h14 h23 h24 h34

end Counting

section Dynamics

variable {c z : ℂ} {U : Set ℂ}

/-- An injective critical orbit is not fixed by the first return. -/
lemma iterate_five_ne_self (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0)) :
    (Tantibar c)^[5] c ≠ c := by
  intro h
  have h0 : Tantibar c 0 = c := by simp [Tantibar]
  have h6 : (Tantibar c)^[6] 0 = (Tantibar c)^[1] 0 := by
    rw [show (6 : ℕ) = 5 + 1 from rfl, Function.iterate_add_apply, Function.iterate_one, h0, h]
  exact absurd (hinj h6) (by norm_num)

/-- The invariant petal of the normalized Fatou coordinate lies in the characteristic basin. -/
theorem exists_invariant_petal
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hconv : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hUdef : U = connectedComponentIn (interior {w : ℂ |
      Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)}) c)
    (hcU : c ∈ U) (hUmap : MapsTo ((Tantibar c)^[10]) U U) :
    ∃ P : Set ℂ, P.Nonempty ∧ P ⊆ U ∧ MapsTo ((Tantibar c)^[5]) P P := by
  obtain ⟨⟨Φ, P, hPo, hPc, hPmap, hPconv, -, -, -, -, hev⟩, -⟩ :=
    Submission.Obl.normalized_fatou_coordinates_five.main_theorem c z hinj hfix hd1 hd2 hconv
  obtain ⟨n, hn⟩ := hev.exists
  have hcn : (Tantibar c)^[10 * n] c ∈ U := by
    rw [Function.iterate_mul]; exact hUmap.iterate n hcU
  refine ⟨P, ⟨_, hn⟩, ?_, hPmap⟩
  have hPsub : P ⊆ interior {w : ℂ |
      Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)} :=
    interior_maximal (fun w hw => hPconv w hw) hPo
  rw [hUdef] at hcn ⊢
  rw [connectedComponentIn_eq hcn]
  exact hPc.subset_connectedComponentIn hn hPsub

/-- The Riemann-map model of `f^5` on the characteristic basin (accepted o041). -/
theorem exists_sqModel
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hconv : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hUdef : U = connectedComponentIn (interior {w : ℂ |
      Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)}) c)
    (hU : c ∈ U ∧ IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ z ∈ frontier U ∧
      MapsTo ((Tantibar c)^[10]) U U) :
    ∃ a b : OpenPartialHomeomorph ℂ ℂ, SqModel ((Tantibar c)^[5]) U c a b := by
  obtain ⟨P, hPn, hPU, hPmap⟩ :=
    exists_invariant_petal hinj hfix hd1 hd2 hconv hUdef hU.1 hU.2.2.2.2.2
  obtain ⟨a, b, -, ha1, ha2, -, -, hb1, hb2, -, -, hbc, hmap, heq⟩ :=
    Submission.characteristic_basin_antiquadratic_cover c z hinj hfix hper hd1 hd2 hconv U hUdef
      hU P ⟨hPn, hPU, hPmap⟩
  exact ⟨a, b, ⟨ha1, ha2, hb1, hb2, hbc, hmap, heq⟩⟩

/-- **The marking.** The reflection `conj ∘ E` of the basin fixes the forward critical orbit
of the first return, i.e. `E (f^{5n} c) = conj (f^{5n} c)`. -/
theorem basin_reflection_marks
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hconv : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hUdef : U = connectedComponentIn (interior {w : ℂ |
      Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)}) c)
    (hU : c ∈ U ∧ IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ z ∈ frontier U ∧
      MapsTo ((Tantibar c)^[10]) U U)
    {E : ℂ → ℂ} (hEU : MapsTo (fun w => conj (E w)) U U)
    (hEinv : ∀ w ∈ U, conj (E (conj (E w))) = w)
    (hEcomm : ∀ w ∈ U, E ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (E w)) :
    MapsTo ((Tantibar c)^[5]) U U ∧
      ∀ n : ℕ, E ((Tantibar c)^[5 * n] c) = conj ((Tantibar c)^[5 * n] c) := by
  obtain ⟨a, b, hM⟩ := exists_sqModel hinj hfix hper hd1 hd2 hconv hUdef hU
  have hTT : ∀ w, (Tantibar c)^[5] ((Tantibar c)^[5] w) = (Tantibar c)^[10] w := by
    intro w; rw [← Function.iterate_add_apply]
  have hιF : ∀ w ∈ U, conj (E ((Tantibar c)^[5] ((Tantibar c)^[5] w))) =
      (Tantibar c)^[5] ((Tantibar c)^[5] (conj (E w))) := by
    intro w hw
    rw [hTT, hTT, hEcomm w hw]
    have h := Submission.Obl.parabolic_boundary_conjugacy_germs.conj_tantibar_iterate c 10
      (conj (E w))
    rw [Complex.conj_conj] at h
    rw [h, Complex.conj_conj]
  obtain ⟨hfc, hfTc⟩ := hM.involution_fixes hU.1 (iterate_five_ne_self hinj) hEU hEinv hιF
  refine ⟨hM.maps, fun n => ?_⟩
  have hall : ∀ n : ℕ, (((Tantibar c)^[5])^[n] c ∈ U ∧
      conj (E (((Tantibar c)^[5])^[n] c)) = ((Tantibar c)^[5])^[n] c) ∧
      (((Tantibar c)^[5])^[n + 1] c ∈ U ∧
      conj (E (((Tantibar c)^[5])^[n + 1] c)) = ((Tantibar c)^[5])^[n + 1] c) := by
    intro n
    induction n with
    | zero => exact ⟨⟨hU.1, hfc⟩, ⟨hM.maps hU.1, hfTc⟩⟩
    | succ k ih =>
      obtain ⟨⟨hk, hkfix⟩, hk1⟩ := ih
      refine ⟨hk1, ?_⟩
      have heq : ((Tantibar c)^[5])^[k + 1 + 1] c =
          (Tantibar c)^[5] ((Tantibar c)^[5] (((Tantibar c)^[5])^[k] c)) := by
        rw [Function.iterate_succ_apply' ((Tantibar c)^[5]) (k + 1),
          Function.iterate_succ_apply' ((Tantibar c)^[5]) k]
      refine ⟨heq ▸ hM.maps (hM.maps hk), ?_⟩
      rw [heq, hιF _ hk, hkfix]
  obtain ⟨⟨-, h⟩, -⟩ := hall n
  rw [Function.iterate_mul]
  have h' := congrArg conj h
  rw [Complex.conj_conj] at h'
  exact h'

/-- The derivative of a chart with analytic inverse does not vanish. -/
lemma deriv_ne_zero_of_chart (E : OpenPartialHomeomorph ℂ ℂ) {w : ℂ} (hw : w ∈ E.source)
    (hE : AnalyticAt ℂ E w) (hEs : AnalyticAt ℂ E.symm (E w)) : deriv E w ≠ 0 := by
  intro h0
  have h1 : HasDerivAt (E.symm ∘ E) (deriv E.symm (E w) * deriv E w) w :=
    hEs.differentiableAt.hasDerivAt.comp w hE.differentiableAt.hasDerivAt
  have h2 : HasDerivAt (E.symm ∘ E) 1 w := by
    apply (hasDerivAt_id w).congr_of_eventuallyEq
    filter_upwards [E.open_source.mem_nhds hw] with u hu
    exact E.left_inv hu
  rw [h0, mul_zero] at h1
  exact zero_ne_one (h1.unique h2)

/-- **The reflection commutes with the first return near the parabolic point.** Accepted o021
gives a petal chart in which `conj ∘ E` is complex conjugation and `f^5` is
`conj (·) + 1/2`; the identity theorem carries the commutation to a neighbourhood of `z`. -/
theorem reflection_commutes_with_return
    (hinj : Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (hconv : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hUdef : U = connectedComponentIn (interior {w : ℂ |
      Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)}) c)
    (hU : c ∈ U ∧ IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ z ∈ frontier U ∧
      MapsTo ((Tantibar c)^[10]) U U)
    {E : OpenPartialHomeomorph ℂ ℂ} (hclU : closure U ⊆ E.source)
    (hEana : AnalyticOnNhd ℂ (fun w => E w) E.source)
    (hEsana : AnalyticOnNhd ℂ (fun w => E.symm w) E.target)
    (hEimage : (fun w => E w) '' U = conj '' U) (hEz : E z = conj z)
    (hEinv : ∀ w ∈ E.source, conj (E (conj (E w))) = w)
    (hEcomm : ∀ w ∈ U, E ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (E w))
    (hnear : ∀ᶠ w in 𝓝 z, E ((Tantibar c)^[10] w) = (Tantibar (conj c))^[10] (E w)) :
    ∃ D : Set ℂ, IsOpen D ∧ z ∈ D ∧ D ⊆ E.source ∧
      MapsTo ((Tantibar c)^[5]) D E.source ∧
      ∀ w ∈ D, conj (E ((Tantibar c)^[5] w)) = (Tantibar c)^[5] (conj (E w)) := by
  have hzU : z ∈ closure U := frontier_subset_closure hU.2.2.2.2.1
  have hzS : z ∈ E.source := hclU hzU
  have hUS : U ⊆ E.source := subset_closure.trans hclU
  have hEU : MapsTo (fun w => conj (E w)) U U := by
    intro w hw
    have hmem : E w ∈ conj '' U := hEimage ▸ mem_image_of_mem _ hw
    obtain ⟨u, hu, hue⟩ := hmem
    simp only
    rw [← hue, Complex.conj_conj]
    exact hu
  obtain ⟨hTU, hmark⟩ := basin_reflection_marks hinj hfix hper hd1 hd2 hconv hUdef hU hEU
    (fun w hw => hEinv w (hUS hw)) hEcomm
  have hEz' : AnalyticAt ℂ E z := hEana z hzS
  have hEd : deriv E z ≠ 0 :=
    deriv_ne_zero_of_chart E hzS hEz' (hEsana _ (E.map_source hzS))
  obtain ⟨-, p, R, hpU, hpconn, hzcl, -, -, -, -, hp5map, hp5, hpιmap, hpι, -, -⟩ :=
    Submission.marked_parabolic_fatou_reflection c z E hinj hfix hper hd1 hd2 hconv hEz' hEd
      hEz hnear ⟨0, fun n _ => hmark n⟩ U hUdef hU
  set T := (Tantibar c)^[5] with hT
  have hTcont : Continuous T :=
    Submission.Obl.parabolic_boundary_conjugacy_germs.continuous_tantibar_iterate c 5
  -- commutation on the petal, by injectivity of the chart
  have hpet : ∀ w ∈ p.source, conj (E (T w)) = T (conj (E w)) := by
    intro w hw
    have h1 : conj (E (T w)) ∈ p.source := hpιmap (hp5map hw)
    have h2 : T (conj (E w)) ∈ p.source := hp5map (hpιmap hw)
    apply p.injOn h1 h2
    rw [hpι _ (hp5map hw), hp5 _ hw, hp5 _ (hpιmap hw), hpι _ hw]
    simp only [map_add, Complex.conj_conj, map_div₀, map_one, map_ofNat]
  -- analytic continuation to a neighbourhood of `z`
  obtain ⟨Q, hQ⟩ := Submission.Obl.normalized_fatou_coordinates_five.exists_Q c
  set O : Set ℂ := E.source ∩ T ⁻¹' E.source with hO
  have hOo : IsOpen O := E.open_source.inter (E.open_source.preimage hTcont)
  have hzO : z ∈ O := ⟨hzS, by rw [mem_preimage, hfix]; exact hzS⟩
  have hpO : p.source ⊆ O := fun w hw =>
    ⟨hUS (hpU hw), hUS (hpU (hp5map hw))⟩
  set D := connectedComponentIn O z with hD
  have hDo : IsOpen D := hOo.connectedComponentIn
  have hzD : z ∈ D := mem_connectedComponentIn hzO
  have hDO : D ⊆ O := connectedComponentIn_subset O z
  have hpD : p.source ⊆ D := by
    have hpre : IsPreconnected (insert z p.source) :=
      hpconn.isPreconnected.subset_closure (subset_insert z p.source)
        (insert_subset_iff.2 ⟨hzcl, subset_closure⟩)
    have := hpre.subset_connectedComponentIn (mem_insert z p.source)
      (insert_subset_iff.2 ⟨hzO, hpO⟩)
    exact (subset_insert z p.source).trans this
  have hk1 : AnalyticOnNhd ℂ (fun w => conj (E (T w))) D := by
    intro w hw
    have hwO := hDO hw
    have hfun : (fun w => conj (E (T w))) =
        (fun u => conj (E (conj u))) ∘ (fun w => Q.eval w) := by
      funext u; simp only [Function.comp, hT, hQ]
    rw [hfun]
    refine AnalyticAt.comp ?_ (Q.differentiable.analyticAt w)
    apply Submission.Obl.symmetric_basin_petal_gluing.analyticAt_conj_comp_conj'
    have : conj (Q.eval w) = T w := by rw [hT, hQ]
    rw [this]
    exact hEana _ hwO.2
  have hk2 : AnalyticOnNhd ℂ (fun w => T (conj (E w))) D := by
    intro w hw
    have hwO := hDO hw
    have hfun : (fun w => T (conj (E w))) =
        (fun u => conj (Q.eval (conj u))) ∘ (fun w => E w) := by
      funext u; simp only [Function.comp, hT, hQ, Complex.conj_conj]
    rw [hfun]
    refine AnalyticAt.comp ?_ (hEana w hwO.1)
    exact Submission.Obl.symmetric_basin_petal_gluing.analyticAt_conj_comp_conj'
      (f := fun v => Q.eval v) (Q.differentiable.analyticAt _)
  obtain ⟨w₀, hw₀⟩ := hpconn.nonempty
  have heq := hk1.eqOn_of_preconnected_of_eventuallyEq hk2 isPreconnected_connectedComponentIn
    (hpD hw₀) (Filter.Eventually.mono (p.open_source.mem_nhds hw₀) hpet)
  exact ⟨D, hDo, hzD, fun w hw => (hDO hw).1, fun w hw => (hDO hw).2, fun w hw => heq hw⟩

end Dynamics

end Submission.Obl.basin_graph_saturation_local_equations
