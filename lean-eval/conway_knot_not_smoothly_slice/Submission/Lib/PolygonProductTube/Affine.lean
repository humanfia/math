import Submission.Lib.PolygonProductTube.Embedding

/-! Invertible affine formulas for the unwrapped tube coordinates. -/

namespace Submission.Lib.PolygonProductTube
open LeanEval.KnotTheory Set Function Filter
open Submission.Lib.PolygonMotion
open scoped Topology
noncomputable section

abbrev xyz := BraidClosure.mkR3

private def coordinate (i : Fin 3) : R3 →ₗ[ℝ] ℝ := (EuclideanSpace.proj i).toLinearMap

private def columns (e w d : R3) (ε : ℝ) : R3 →ₗ[ℝ] R3 :=
  (coordinate 0).smulRight e + ((ε • coordinate 1).smulRight w) + ((ε • coordinate 2).smulRight d)

private theorem columns_apply (e w d : R3) (ε : ℝ) (v : R3) :
    columns e w d ε v = (v 0) • e + (ε*v 1) • w + (ε*v 2) • d := rfl

private theorem columns_injective {e w d : R3} {ε : ℝ} (hd : d 2 = 1)
    (hε : ε ≠ 0) (hw : crossForm d e w ≠ 0) : Injective (columns e w d ε) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro v hv
  rw [columns_apply] at hv
  have h₀ := congrArg (crossForm d w) hv
  have h₁ := congrArg (crossForm d e) hv
  simp only [map_add,map_smul,cross_self,cross_direction hd,map_zero,smul_eq_mul,mul_zero,
    add_zero,zero_add] at h₀ h₁
  have h₀' : v 0 = 0 := (mul_eq_zero.mp h₀).resolve_right (by simpa only [cross_swap d w e,neg_ne_zero] using hw)
  have h₁' : v 1 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right hw)).resolve_left hε
  simp only [h₀',h₁',mul_zero,zero_smul,add_zero,zero_add] at hv
  have h₂ := congrArg (fun x : R3 => x 2) hv
  change (ε * v 2) * d 2 = 0 at h₂
  rw [hd,mul_one] at h₂
  have h₂' := (mul_eq_zero.mp h₂).resolve_left hε
  apply PiLp.ext
  intro i
  fin_cases i <;> assumption

/-- Build an affine equivalence from the edge direction, transverse direction
and vertical direction, placing the parameter value `s=i` at `p`. -/
def cellEquiv (p e w d : R3) (ε i : ℝ) (hd : d 2 = 1) (hε : ε ≠ 0)
    (hw : crossForm d e w ≠ 0) : R3 ≃ᵃ[ℝ] R3 :=
  let hinj := columns_injective hd hε hw
  let hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj
  (LinearEquiv.ofBijective (columns e w d ε) ⟨hinj,hsurj⟩).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ R3 (p-i • e))

theorem cellEquiv_apply (p e w d : R3) (ε i : ℝ) (hd : d 2 = 1) (hε : ε ≠ 0)
    (hw : crossForm d e w ≠ 0) (s u v : ℝ) :
    cellEquiv p e w d ε i hd hε hw (xyz s u v) =
      p + (s-i) • e + (ε*u) • w + (ε*v) • d := by
  change p - i • e + (s • e + (ε*u) • w + (ε*v) • d) = _
  module

theorem bend_cases (ε t u : ℝ) : bend ε t u = -(ε*t) ∨ bend ε t u = ε*t ∨ bend ε t u = u := by
  unfold bend
  rcases le_total (min (ε*t) u) (-(ε*t)) with h | h
  · exact Or.inl (max_eq_left h)
  rw [max_eq_right h]
  exact Or.inr (min_choice ..)

theorem cell_formulas {P : PLKnot} (F : Frame P) {i : ℤ} {ε : ℝ} (hε : 0 < ε) (h : Small F i ε) :
    ∃ G : Finset (R3 ≃ᵃ[ℝ] R3), ∀ s a, ∃ g ∈ G, g (xyz s a.1 a.2) = cell F i ε (s-i) a := by
  classical
  let e := edgeVelocity P i
  let w := F.w i
  let w' := F.w (i+1)
  let p := vertex P i
  let A := sideForm F i
  have hA (z : R3) : A z = crossForm F.d z w := side_eval F i z
  have hAw : A w = 0 := (hA w).trans (cross_self ..)
  have hpos (c : ℝ) (hc : |c| = ε) : 0 < crossForm F.d (e+c • (w'-w)) w := by
    rw [← hA, map_add,map_smul,map_sub,hAw,sub_zero,smul_eq_mul]
    have hsmall : |A w'| * ε < A e := by simpa only [abs_of_pos hε] using h.2.1
    have hh := neg_abs_le (c*A w')
    rw [abs_mul,hc,mul_comm] at hh
    linarith
  have hm := (hpos (-ε) (by simp [abs_of_pos hε])).ne'
  have hp := (hpos ε (abs_of_pos hε)).ne'
  have he : crossForm F.d e w' ≠ 0 := (show 0 < crossForm F.d e w' by simpa [e,w'] using F.left (i+1)).ne'
  let g₀ := cellEquiv p (e + (-ε) • (w'-w)) w F.d ε i F.height hε.ne' hm
  let g₁ := cellEquiv p (e + ε • (w'-w)) w F.d ε i F.height hε.ne' hp
  let g₂ := cellEquiv p e w' F.d ε i F.height hε.ne' he
  refine ⟨{g₀,g₁,g₂},fun s a => ?_⟩
  have hcell : cell F i ε (s-i) a =
      p + (s-i) • e + (ε*(a.1:ℝ)) • w + bend ε (s-i) (ε*(a.1:ℝ)) • (w'-w) + (ε*(a.2:ℝ)) • F.d := by
    simp [cell,point,abs_of_pos hε,p,e,w,w']
  rcases bend_cases ε (s-i) (ε*(a.1:ℝ)) with hb | hb | hb
  · refine ⟨g₀,by simp,?_⟩
    rw [hcell,hb,cellEquiv_apply]
    module
  · refine ⟨g₁,by simp,?_⟩
    rw [hcell,hb,cellEquiv_apply]
    module
  · refine ⟨g₂,by simp,?_⟩
    rw [hcell,hb,cellEquiv_apply]
    module

theorem sweep_formulas {P : PLKnot} (F : Frame P) {ε : ℝ} (hε : 0 < ε) (h : ∀ i, Small F i ε) :
    ∃ G : Finset (R3 ≃ᵃ[ℝ] R3), ∀ s ∈ Ico (0:ℝ) P.vertices.length, ∀ a : Fiber,
      ∃ g ∈ G, g (xyz s a.1 a.2) = sweep F ε s a := by
  classical
  choose G hG using fun i : Fin P.vertices.length => cell_formulas F hε (h i.val)
  refine ⟨Finset.univ.biUnion G,fun s hs a => ?_⟩
  let i : Fin P.vertices.length := ⟨⌊s⌋₊,(Nat.floor_lt hs.1).mpr hs.2⟩
  have hi : ((i.val:ℕ):ℤ) = ⌊s⌋ := Int.natCast_floor_eq_floor hs.1
  obtain ⟨g,hg,he⟩ := hG i s a
  refine ⟨g,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hg⟩,?_⟩
  simpa only [hi,sweep,Int.fract] using he

private theorem nearby_compact_ranges {A B : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace B] (G : ℝ → A → B) (hc : Continuous (uncurry G)) {U : Set B}
    (ho : IsOpen U) (hzero : ∀ a, G 0 a ∈ U) : ∀ᶠ ε : ℝ in 𝓝 0, range (G ε) ⊆ U := by
  have hz : ({0} : Set ℝ) ×ˢ (univ : Set A) ⊆ (uncurry G) ⁻¹' U := by
    rintro ⟨ε,a⟩ ⟨hε,_⟩
    obtain rfl := mem_singleton_iff.mp hε
    exact hzero a
  obtain ⟨V,W,hV,_,h₀,huniv,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (ho.preimage hc) hz
  filter_upwards [hV.mem_nhds (h₀ (mem_singleton 0))] with ε hε
  rintro _ ⟨z,rfl⟩
  exact h (show (ε,z) ∈ V ×ˢ W from ⟨hε,huniv (mem_univ z)⟩)

/-- An arbitrary prescribed open neighborhood of the polygon contains the
entire image of every sufficiently thin tube. -/
theorem eventually_inside {P : PLKnot} (F : Frame P) {U : Set R3} (ho : IsOpen U)
    (hU : P.image ⊆ U) : ∀ᶠ ε : ℝ in 𝓝 0, range (solidMap F ε) ⊆ U := by
  have hn : (0:ℝ) < P.vertices.length := by exact_mod_cast (by have := P.three_le; omega : 0 < P.vertices.length)
  let : Fact ((0:ℝ) < P.vertices.length) := ⟨hn⟩
  apply nearby_compact_ranges (solidMap F) (continuous_solidMap F) ho
  rintro ⟨x,a⟩
  let s := AddCircle.equivIco (P.vertices.length:ℝ) 0 x
  have hs : ((s:ℝ) : AddCircle (P.vertices.length:ℝ)) = x := AddCircle.coe_equivIco (a := 0)
  rw [← hs,solidMap_coe,sweep_zero]
  exact hU ⟨s,⟨s.2.1,s.2.2.trans_eq (zero_add _)⟩,rfl⟩

end
end Submission.Lib.PolygonProductTube
