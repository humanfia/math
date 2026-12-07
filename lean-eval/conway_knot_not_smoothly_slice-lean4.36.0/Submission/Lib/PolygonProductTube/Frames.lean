import Submission.Lib.PolygonProductTube.Cell

/-! Planar projection and compatible transverse frames at all polygon corners. -/

namespace Submission.Lib.PolygonProductTube

open LeanEval.KnotTheory Set Function Submodule Module
open Submission.Lib.PolygonMotion
open scoped Topology
noncomputable section

def index (P : PLKnot) (k : ℤ) : Fin P.vertices.length :=
  ⟨(k % P.vertices.length).toNat, by
    have hn : (0 : ℤ) < P.vertices.length := by have := P.three_le; omega
    have := Int.emod_lt_of_pos k hn
    omega⟩

theorem index_cast (P : PLKnot) (k : ℤ) :
    ((index P k).val : ℤ) = k % (P.vertices.length : ℤ) := by
  have hn : (0 : ℤ) < P.vertices.length := by have := P.three_le; omega
  exact Int.toNat_of_nonneg (Int.emod_nonneg k hn.ne')

theorem index_periodic (P : PLKnot) : Periodic (index P) (P.vertices.length : ℤ) := by
  intro k
  ext
  simp [index]

theorem edge_periodic (P : PLKnot) : Periodic (edgeVelocity P) (P.vertices.length : ℤ) := by
  intro k
  simp [edgeVelocity,vertex,add_right_comm k (P.vertices.length : ℤ) 1]

theorem periodic_index {E : Type*} {P : PLKnot} {f : ℤ → E}
    (hf : Periodic f (P.vertices.length : ℤ)) (k : ℤ) : f (index P k).val = f k := by
  rw [index_cast, Int.emod_def, mul_comm (P.vertices.length : ℤ)]
  exact hf.sub_zsmul_eq _

private def coord (i : Fin 3) : R3 →ₗ[ℝ] ℝ := (EuclideanSpace.proj i).toLinearMap

/-- Choose a nonhorizontal vertical direction avoiding all edge-pair spans.
The finite union argument also occurs in the private direction lemma in
Submission.Lib.PolygonRibbon. -/
theorem exists_frame_direction (P : PLKnot) :
    ∃ d : R3, d 2 = 1 ∧ ∀ i j : ℤ,
      d ∉ span ℝ ({edgeVelocity P i, edgeVelocity P j} : Set R3) := by
  classical
  let J := Fin P.vertices.length
  let v (i : J) := edgeVelocity P i.val
  let S : Option (J × J) → Submodule ℝ R3
    | none => (coord 2).ker
    | some (i,j) => span ℝ {v i,v j}
  have hproper (q : Option (J × J)) : S q ≠ ⊤ := by
    cases q with
    | none =>
      change (coord 2).ker ≠ ⊤
      intro h
      have he := LinearMap.congr_fun (LinearMap.ker_eq_top.mp h) (BraidClosure.mkR3 0 0 1)
      change (1 : ℝ) = 0 at he
      exact one_ne_zero he
    | some q =>
      let s : Finset R3 := {v q.1,v q.2}
      have he : (s : Set R3) = {v q.1,v q.2} := by ext x; simp [s]
      have hs := finrank_span_finset_le_card (R := ℝ) s
      have hcard : s.card ≤ 2 := by
        simpa [s] using Finset.card_insert_le (v q.1) ({v q.2} : Finset R3)
      intro h
      change span ℝ {v q.1,v q.2} = ⊤ at h
      change finrank ℝ (span ℝ (s : Set R3)) ≤ _ at hs
      rw [he,h,finrank_top,finrank_euclideanSpace_fin] at hs
      omega
  have hdense (q) : Dense (S q : Set R3)ᶜ := by
    rw [dense_iff_closure_eq, closure_compl,
      not_nonempty_iff_eq_empty.mp (fun h => hproper q ((S q).eq_top_of_nonempty_interior' h)),
      compl_empty]
  obtain ⟨c,hc⟩ := (dense_iInter_of_isOpen (fun q =>
    (S q).isClosed_of_finiteDimensional.isOpen_compl) hdense).nonempty
  have h2 : c 2 ≠ 0 := mem_iInter.mp hc none
  refine ⟨(c 2)⁻¹ • c,?_,?_⟩
  · change (c 2)⁻¹ * c 2 = 1
    exact inv_mul_cancel₀ h2
  · intro i j h
    have h' : c ∈ span ℝ {edgeVelocity P i,edgeVelocity P j} :=
      (Submodule.smul_mem_iff _ (inv_ne_zero h2)).mp h
    apply mem_iInter.mp hc (some (index P i,index P j))
    change c ∈ span ℝ {edgeVelocity P (index P i).val,edgeVelocity P (index P j).val}
    simpa only [periodic_index (edge_periodic P)] using h'

def screenX (d : R3) : R3 →ₗ[ℝ] ℝ := coord 0 - d 0 • coord 2
def screenY (d : R3) : R3 →ₗ[ℝ] ℝ := coord 1 - d 1 • coord 2
def screen (d : R3) : R3 →ₗ[ℝ] ℝ × ℝ := (screenX d).prod (screenY d)

theorem screen_direction {d : R3} (hd : d 2 = 1) : screen d d = 0 := by
  change (d 0-d 0*d 2, d 1-d 1*d 2) = (0,0)
  simp [hd]

theorem eq_smul_of_screen_eq_zero {d x : R3} (hd : d 2 = 1) (hx : screen d x = 0) :
    x = (x 2) • d := by
  have hx₀ := congrArg Prod.fst hx
  have hx₁ := congrArg Prod.snd hx
  change x 0-d 0*x 2 = 0 at hx₀
  change x 1-d 1*x 2 = 0 at hx₁
  apply PiLp.ext
  intro i
  fin_cases i
  · change x 0 = x 2*d 0; linarith
  · change x 1 = x 2*d 1; linarith
  · change x 2 = x 2*d 2; simp [hd]

/-- Signed planar area after projection parallel to the chosen direction. -/
def crossForm (d e : R3) : R3 →ₗ[ℝ] ℝ :=
  (screenX d e) • screenY d - (screenY d e) • screenX d

theorem cross_swap (d e w : R3) : crossForm d e w = -crossForm d w e := by
  change screenX d e * screenY d w - screenY d e * screenX d w =
    -(screenX d w * screenY d e - screenY d w * screenX d e)
  ring

theorem cross_self (d e : R3) : crossForm d e e = 0 := by linarith [cross_swap d e e]

theorem cross_direction {d : R3} (hd : d 2 = 1) (e : R3) : crossForm d e d = 0 := by
  have hx := congrArg Prod.fst (screen_direction hd)
  have hy := congrArg Prod.snd (screen_direction hd)
  change screenX d d = 0 at hx
  change screenY d d = 0 at hy
  simp [crossForm,hx,hy]

theorem exists_corner_frame {d e f : R3} (hd : d 2 = 1)
    (hg : d ∉ span ℝ ({e,f} : Set R3)) (L : R3 →ₗ[ℝ] ℝ) (he : 0 < L e) (hf : 0 < L f) :
    ∃ w : R3, 0 < crossForm d e w ∧ 0 < crossForm d f w := by
  have hzero : (0 : ℝ × ℝ) ∉ segment ℝ (screen d e) (screen d f) := by
    rintro ⟨a,b,ha,hb,hab,hs⟩
    let x := a • e + b • f
    have hxs : screen d x = 0 := by simpa [x] using hs
    have hxd := eq_smul_of_screen_eq_zero hd hxs
    have hm : x ∈ span ℝ ({e,f} : Set R3) := mem_span_pair.mpr ⟨a,b,rfl⟩
    have h₂ : x 2 = 0 := by
      by_contra hn
      rw [hxd] at hm
      exact hg ((Submodule.smul_mem_iff _ hn).mp hm)
    rw [h₂,zero_smul] at hxd
    have hL := congrArg L hxd
    simp only [x,map_add,map_smul,smul_eq_mul,map_zero] at hL
    rcases ha.eq_or_lt with ha | ha
    · rw [← ha,zero_add] at hab
      simp [← ha,hab] at hL
      linarith
    · linarith [mul_pos ha he,mul_nonneg hb hf.le]
  have hcompact : IsCompact (segment ℝ (screen d e) (screen d f)) := by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  obtain ⟨M,m,hm,hM⟩ := geometric_hahn_banach_point_closed
    (convex_segment ..) hcompact.isClosed hzero
  have hm' : 0 < m := by simpa using hm
  let w := BraidClosure.mkR3 (-(M (0,1))) (M (1,0)) 0
  have hw (z : R3) : crossForm d z w = M (screen d z) := by
    have hs : screen d z = (screenX d z) • (1,0) + (screenY d z) • (0,1) := by
      ext <;> simp [screen]
    rw [hs,map_add,map_smul,map_smul]
    change screenX d z * (M (1,0)-d 1*0) - screenY d z*(-M (0,1)-d 0*0) =
      screenX d z * M (1,0) + screenY d z * M (0,1)
    ring
  exact ⟨w, hw e ▸ hm'.trans (hM _ (left_mem_segment ..)),
    hw f ▸ hm'.trans (hM _ (right_mem_segment ..))⟩

/-- A single vertical direction and a periodic transverse frame with positive
orientation on both sides of every corner of any simple polygon. -/
theorem exists_polygon_frames (P : PLKnot) (hP : P.IsSimple) :
    ∃ (d : R3) (w : ℤ → R3), d 2 = 1 ∧ Periodic w (P.vertices.length : ℤ) ∧
      ∀ k, 0 < crossForm d (edgeVelocity P (k-1)) (w k) ∧
        0 < crossForm d (edgeVelocity P k) (w k) := by
  obtain ⟨d,hd,hg⟩ := exists_frame_direction P
  have h (i : Fin P.vertices.length) : ∃ w, 0 < crossForm d (edgeVelocity P (i.val-1)) w ∧
      0 < crossForm d (edgeVelocity P i.val) w := by
    obtain ⟨L,m,hm,he,hf⟩ := positive_corner P hP i.val
    exact exists_corner_frame hd (hg _ _) L.toLinearMap (hm.trans he) (hm.trans hf)
  choose w hw using h
  refine ⟨d,w ∘ index P,hd,(index_periodic P).comp w,?_⟩
  intro k
  have hprev : Periodic (fun j => edgeVelocity P (j-1)) (P.vertices.length : ℤ) := by
    intro i
    dsimp only
    rw [show i+(P.vertices.length : ℤ)-1 = i-1+P.vertices.length by omega]
    exact edge_periodic P _
  exact ⟨(periodic_index hprev k) ▸ (hw (index P k)).1,
    (periodic_index (edge_periodic P) k) ▸ (hw (index P k)).2⟩

end
end Submission.Lib.PolygonProductTube
