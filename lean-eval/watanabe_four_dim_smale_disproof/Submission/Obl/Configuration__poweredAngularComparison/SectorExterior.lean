import Submission.Obl.Configuration__poweredAngularComparison.SectorSpace

namespace Submission.Obl.Configuration__poweredAngularComparison

open Set Filter Topology NormedSpace
open Submission.Lib TetrahedronIntegral TetrahedronDegree
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff

noncomputable section

theorem pull_germ {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f g : X → Y} {x : X} (he : f =ᶠ[𝓝 x] g) (A : ThreeForm Y) :
    pull f A x = pull g A x := by simp only [pull,he.self_of_nhds,he.fderiv_eq]

theorem directionForm_germ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d : ℕ) (a : X → ℝ) {v w : X → E} {x : X}
    (h : (NormedSpace.normalize ∘ v) =ᶠ[𝓝 x] NormedSpace.normalize ∘ w) : directionForm d a v x = directionForm d a w x := by
  have h₁ : directionArguments a v =ᶠ[𝓝 x] directionArguments a w := h.mono fun y hy ↦ Prod.ext rfl hy
  have h₂ : directionArguments a (fun y ↦ -v y) =ᶠ[𝓝 x] directionArguments a (fun y ↦ -w y) := by
    filter_upwards [h] with y hy
    apply Prod.ext (by rfl)
    simpa only [directionArguments,normalize_neg,Function.comp_apply] using congrArg Neg.neg hy
  simp only [directionForm,pull_germ h₁,pull_germ h₂]

namespace GapSector

def displacement (p : SmoothLoop) (q : Base) (x : E) := q.1 • (p.motion (q.2,x) - x)

theorem displacement_far (p : SmoothLoop) {q : Base} (hq : q ∈ square) {x : E} (hx : 1 < ‖x‖) :
    displacement p q x = 0 := by
  obtain ⟨r,hr,H⟩ := p.collar
  simp [displacement,(H q hq x (hr.trans hx)).1]

def pole (O : Order) (v : Fin 5) (z : Z) : Prop := denominator O 0 v (scales z) = 0

def localShift (p : SmoothLoop) (O : Order) (c : Z) (i : Fin 5) (z : Z) : E :=
  if denominator O 0 i (scales c) = 0 then 0 else displacement p (base z) (rationalPoint O i (scales z))

def farVector (p : SmoothLoop) (O : Order) (c : Z) (i j : Fin 5) (z : Z) : E :=
  unitVector O i j (scales z) + denominator O i j (scales z) • (localShift p O c j z - localShift p O c i z)

def farEdge {p : SmoothLoop} (G : DirectionMap p) (O : Order) (c : Z) (i j : Fin 5) :=
  directionForm G.degree clock (farVector p O c i j)

theorem smooth_localShift (p : SmoothLoop) (O : Order) (c : Z) (i : Fin 5) : ContDiffAt ℝ ∞ (localShift p O c i) c := by
  unfold localShift
  split_ifs with h
  · exact contDiffAt_const
  · have hx := (smoothAt_rationalPoint O i h).comp c smooth_scales.contDiffAt
    exact smooth_base.contDiffAt.fst.smul (((p.smooth_motion.contDiffAt.comp c (smooth_base.contDiffAt.snd.prodMk hx))).sub hx)

theorem smooth_farVector (p : SmoothLoop) (O : Order) (c : Z) (i j : Fin 5) : ContDiffAt ℝ ∞ (farVector p O c i j) c :=
  ((smooth_unitVector O i j).comp smooth_scales).contDiffAt.add
    (((smooth_segment _ _).comp smooth_scales).contDiffAt.smul ((smooth_localShift p O c j).sub (smooth_localShift p O c i)))

theorem pole_dichotomy (O : Order) {c : Z} {i j : Fin 5} (h : pole O i c ∨ pole O j c) :
    denominator O i j (scales c) = 0 ∨ (pole O i c ∧ pole O j c) := by
  by_cases he : denominator O i j (scales c) = 0
  · exact Or.inl he
  right
  have he' : denominator O j i (scales c) ≠ 0 := by simpa only [denominator,peak_comm O j i] using he
  rcases h with hi | hj
  · exact ⟨hi,by by_contra hp; exact den_finite O hp he' hi⟩
  · exact ⟨by by_contra hp; exact den_finite O hp he hj,hj⟩

theorem farVector_ne (p : SmoothLoop) (O : Order) {c : Z} (hc : c ∈ closedBox 3) {i j : Fin 5} (hij : i ≠ j)
    (h : pole O i c ∨ pole O j c) : farVector p O c i j c ≠ 0 := by
  rcases pole_dichotomy O h with he | ⟨hi,hj⟩
  · simpa [farVector,he] using unitVector_ne O hij (scales_nonneg hc)
  · simpa [farVector,localShift,show denominator O 0 i (scales c) = 0 from hi,
      show denominator O 0 j (scales c) = 0 from hj] using unitVector_ne O hij (scales_nonneg hc)

theorem shift_agrees (p : SmoothLoop) (O : Order) (c : Z) {i : Fin 5} (hn : i ≠ 0) :
    ∀ᶠ z in 𝓝 c, z ∈ box 3 → localShift p O c i z = displacement p (base z) (position O i (scales z)) := by
  by_cases hi : pole O i c
  · have h := (smooth_scales.continuous.continuousAt (x := c)).eventually (escape_norm O hn hi 1)
    filter_upwards [h] with z hz hbox
    simp [localShift,show denominator O 0 i (scales c) = 0 from hi,displacement_far p (base_mem (box_closed hbox)) (hz (pos_scales hbox))]
  · exact .of_forall fun z hbox ↦ by
      simp [localShift,show denominator O 0 i (scales c) ≠ 0 from hi,rationalPoint_eq O i (pos_scales hbox)]

theorem actual_farVector (p : SmoothLoop) (O : Order) {c : Z} {i j : Fin 5} (hi : i ≠ 0) (hj : j ≠ 0)
    (h : pole O i c ∨ pole O j c) :
    ∀ᶠ z in 𝓝 c, z ∈ box 3 → exteriorDifference p (rawPair O i j z).2 =
      level (O.rank none) (peak O i j) (scales z) • farVector p O c i j z := by
  filter_upwards [shift_agrees p O c hi,shift_agrees p O c hj] with z h₁ h₂ hz
  have H : exteriorDifference p (rawPair O i j z).2 =
      (position O j (scales z) - position O i (scales z)) + (localShift p O c j z - localShift p O c i z) := by
    rw [h₁ hz,h₂ hz]
    unfold exteriorDifference rawPair displacement
    dsimp only
    abel
  rw [H,position_sub O i j (pos_scales hz),farVector,smul_add,smul_smul]
  rcases pole_dichotomy O h with he | ⟨h₁,h₂⟩
  · have hnum := num_of_pole O he
    have hb := segment_pos (pos_scales hz) (O.rank none) (peak O i j)
    change _ = _ + ((numerator O i j (scales z) / denominator O i j (scales z)) * denominator O i j (scales z)) • _
    rw [div_mul_cancel₀ _ (show denominator O i j (scales z) ≠ 0 from hb.ne'),hnum]
    simp
  · simp [localShift,show denominator O 0 i (scales c) = 0 from h₁,show denominator O 0 j (scales c) = 0 from h₂]

theorem rawEdge_far {p : SmoothLoop} (G : DirectionMap p) (w : Propagator p) (O : Order) {c : Z} {i j : Fin 5}
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) (h : pole O i c ∨ pole O j c) :
    rawEdge G w O i j =ᶠ[𝓝[box 3] c] farEdge G O c i j := by
  obtain ⟨R,hR,H⟩ := physicalForm_exterior G w
  have hfar : ∀ᶠ z in 𝓝 c, z ∈ box 3 → R < max ‖position O i (scales z)‖ ‖position O j (scales z)‖ := by
    rcases h with hp | hp
    · filter_upwards [(smooth_scales.continuous.continuousAt (x := c)).eventually (escape_norm O hi hp R)] with y hy hb
      exact lt_max_of_lt_left (hy (pos_scales hb))
    · filter_upwards [(smooth_scales.continuous.continuousAt (x := c)).eventually (escape_norm O hj hp R)] with y hy hb
      exact lt_max_of_lt_right (hy (pos_scales hb))
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hfar,eventually_eventually_nhds.mpr (actual_farVector p O hi hj h)] with z hz hA hbox
  have hs := pos_scales hbox
  have hf := (smooth_rawPair O i j hs).differentiableAt (by simp)
  have hroot := pairModel_valid (z := (rawPair O i j z).2) (base_mem (box_closed hbox)) (position_ne O hij hs)
  have hr : 0 < (pairModel (rawPair O i j z).2).1.2.1 := norm_pos_iff.mpr (sub_ne_zero.mpr (position_ne O hij hs).symm)
  have hbnd : 20 < pairBound (pairModel (rawPair O i j z).2) := by
    change 20 < max ‖((modelPair ∘ pairModel) _).2.1‖ ‖((modelPair ∘ pairModel) _).2.2‖
    rw [modelPair_pairModel]
    exact hR.trans (hz hbox)
  have hn : exteriorDifference p (rawPair O i j z).2 ≠ 0 := by
    have Hn := exteriorVector_ne p hroot hr hbnd
    change exteriorDifference p ((modelPair ∘ pairModel) _) ≠ 0 at Hn
    rwa [modelPair_pairModel] at Hn
  rw [rawEdge,pull_eq_of_value (rawPair O i j) (H _ (base_mem (box_closed hbox)) (position_ne O hij hs) (hz hbox)),
    pull_directionForm G.degree hf contDiffAt_fst ((smooth_exteriorDifference p).comp contDiff_snd).contDiffAt hn]
  apply directionForm_germ
  filter_upwards [hA,(box_isOpen 3).mem_nhds hbox] with y hy hb
  exact (congrArg NormedSpace.normalize (hy hb)).trans (normalize_smul_of_pos (level_pos (pos_scales hb) _ _) _)

end GapSector
end
end Submission.Obl.Configuration__poweredAngularComparison
