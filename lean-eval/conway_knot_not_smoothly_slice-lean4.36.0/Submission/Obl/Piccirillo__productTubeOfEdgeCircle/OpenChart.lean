import Submission.Obl.Piccirillo__productTubeOfEdgeCircle.Domain
import ChallengeDeps
import LeanPool.Brouwer.Brouwer

/-! The Euclidean open-image theorem for application to the interior of a tube. -/

namespace Submission.Obl.Piccirillo__productTubeOfEdgeCircle.TubeModel
open LeanEval.KnotTheory Metric Set Function Topology
open Submission.Obl.Piccirillo__productTubeOfEdgeCircle.Domain
noncomputable section

private abbrev Ball := closedBall (0 : R3) 1
private abbrev Simplex := Brouwer.standardSimplex ℝ (Fin 4)

private def retract (v : R3) : Ball :=
  ⟨(max 1 ‖v‖)⁻¹ • v,by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    rw [inv_mul_eq_div]
    exact (div_le_one (lt_of_lt_of_le zero_lt_one (le_max_left ..))).mpr (le_max_right ..)⟩

private theorem continuous_retract : Continuous retract := by
  apply Continuous.subtype_mk
  exact ((continuous_const.max continuous_norm).inv₀ (fun v =>
    (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖v‖)).ne')).smul continuous_id

private theorem retract_ball (v : Ball) : retract v.val = v := by
  apply Subtype.ext
  simp [retract,max_eq_left (mem_closedBall_zero_iff.mp v.2)]

private def embedBall (v : Ball) : Simplex :=
  let w (i : Fin 3) := (v.val i+1)/6
  ⟨![w 0,w 1,w 2,1-(w 0+w 1+w 2)],by
    have hb (i : Fin 3) : |v.val i| ≤ 1 := (PiLp.norm_apply_le v.val i).trans (mem_closedBall_zero_iff.mp v.2)
    have hw (i : Fin 3) : 0 ≤ w i ∧ w i ≤ 1/3 := by
      have h := abs_le.mp (hb i)
      unfold w
      constructor <;> linarith [h.1,h.2]
    constructor
    · intro i
      fin_cases i <;> simp <;> linarith [(hw 0).1,(hw 0).2,(hw 1).1,(hw 1).2,(hw 2).1,(hw 2).2]
    · simp [Fin.sum_univ_succ]; ring⟩

private theorem continuous_embedBall : Continuous embedBall := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i <;> dsimp [embedBall] <;> fun_prop

private def projectSimplex (x : Simplex) : Ball := retract <| WithLp.toLp 2
  (fun i : Fin 3 => 6*x.val i.castSucc - 1)

private theorem continuous_projectSimplex : Continuous projectSimplex := by
  apply continuous_retract.comp
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  exact (continuous_const.mul ((continuous_apply i.castSucc).comp continuous_subtype_val)).sub continuous_const

private theorem retract_embed (v : Ball) : projectSimplex (embedBall v) = v := by
  unfold projectSimplex
  apply Eq.trans _ (retract_ball v)
  apply congrArg retract
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [embedBall] <;> ring

local instance fixedPointThree : BrouwerFixedPoint R3 where
  brouwer_fixed_point f hf := by
    let G : Simplex → Simplex := fun z => embedBall (f (projectSimplex z))
    obtain ⟨z,hz⟩ := Brouwer (n := (4 : ℕ+)) G
      (continuous_embedBall.comp (hf.comp continuous_projectSimplex))
    refine ⟨projectSimplex z,?_⟩
    simpa only [G,retract_embed] using congrArg projectSimplex hz

theorem open_image {U : Set R3} {g : R3 → R3} (hU : IsOpen U) (hc : ContinuousOn g U)
    (hi : InjOn g U) : IsOpen (g '' U) := invariance_of_domain_open_map g U hU hc hi

/-- Restrict an embedding of a subset of three-space to a nonempty ambient
open subset of its domain, extending the functions to an open partial chart. -/
theorem open_chart {D U : Set R3} {f : D → R3} (hf : IsEmbedding f)
    (hU : IsOpen U) (hne : U.Nonempty) (hUD : U ⊆ D) :
    ∃ c : OpenPartialHomeomorph R3 R3, c.source = U ∧ ∀ x : U, c (x:R3) = f ⟨x,hUD x.2⟩ := by
  classical
  let : Nonempty U := hne.to_subtype
  let g : U → R3 := f ∘ inclusion hUD
  have hgi : IsEmbedding g := hf.comp (IsEmbedding.inclusion hUD)
  let ext (x : R3) := if hx : x ∈ U then g ⟨x,hx⟩ else 0
  have hres (x : U) : ext x = g x := by simp [ext,x.2]
  have hcont : ContinuousOn ext U := continuousOn_iff_continuous_domRestrict.mpr
    (hgi.continuous.congr fun x => (hres x).symm)
  have hinj : InjOn ext U := by
    intro x hx y hy he
    apply congrArg Subtype.val (hgi.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) ?_)
    simpa only [← hres] using he
  have he : ext '' U = range g := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,(hres ⟨x,hx⟩).symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x,x.2,hres x⟩
  have hg : IsOpenEmbedding g := ⟨hgi,he ▸ open_image hU hcont hinj⟩
  let src := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → R3)
  let dst := hg.toOpenPartialHomeomorph g
  refine ⟨src.symm.trans dst,?_,?_⟩
  · simp [src,dst]
  · intro x
    change g (src.symm (x:R3)) = _
    rw [show src.symm (x:R3) = x from hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_left_inv _]
    rfl

end
end Submission.Obl.Piccirillo__productTubeOfEdgeCircle.TubeModel
