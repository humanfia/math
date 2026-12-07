import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.RimParameters
import Submission.Lib.DiskMeridians

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass

open Set Function Topology
open scoped unitInterval Real
noncomputable section

def phaseCircle (t : ℝ) : Circle := Circle.exp (2*Real.pi*t)
theorem coe_phaseCircle (t : ℝ) : (phaseCircle t : ℂ) = phase t := (phase_exp t).symm

theorem phaseCircle_eq {s t : ℝ} : phaseCircle s = phaseCircle t ↔ ∃ k : ℤ, s = t+k := by
  rw [← phase_eq_iff,← coe_phaseCircle,← coe_phaseCircle]
  exact ⟨congrArg (fun z : Circle => (z : ℂ)),Subtype.ext⟩

theorem phaseCircle_continuous : Continuous phaseCircle := by unfold phaseCircle; fun_prop

theorem phaseCircle_surjective : Surjective (fun t : I => phaseCircle t) := by
  intro z
  let e := AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero
  obtain ⟨s, hs, he⟩ : e.symm z ∈ ((↑) : ℝ → AddCircle (1:ℝ)) '' Icc 0 (0+1) := by
    rw [AddCircle.coe_image_Icc_eq]; trivial
  refine ⟨⟨s,by simpa using hs⟩,?_⟩
  have := congrArg e he
  simpa [e, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, phaseCircle] using this

variable {X : Type*} [TopologicalSpace X]

private theorem loop_eq_of_phase {x : X} (p : Path x x) {s t : I}
    (he : phaseCircle s = phaseCircle t) : p s = p t := by
  obtain ⟨k,hk⟩ := phaseCircle_eq.mp he
  have hlo : (-1:ℝ) ≤ k := by linarith [s.2.1,t.2.2]
  have hhi : (k:ℝ) ≤ 1 := by linarith [s.2.2,t.2.1]
  have h₁ : (-1:ℤ) ≤ k := by exact_mod_cast hlo
  have h₂ : k ≤ 1 := by exact_mod_cast hhi
  interval_cases k
  · norm_num at hk
    rw [show s=0 from Subtype.ext (by change s.val=0; linarith [t.2.2,s.2.1]),
      show t=1 from Subtype.ext (by change t.val=1; linarith [t.2.2,s.2.1]),p.source,p.target]
  · exact congrArg p (Subtype.ext (by simpa using hk))
  · norm_num at hk
    rw [show s=1 from Subtype.ext (by change s.val=1; linarith [t.2.1,s.2.2]),
      show t=0 from Subtype.ext (by change t.val=0; linarith [t.2.1,s.2.2]),p.source,p.target]

/-- Descend a parametrized loop to the angular circle. -/
def onCircle {x : X} (p : Path x x) : C(Circle,X) where
  toFun := fun z => p ((phaseCircle_surjective z).choose)
  continuous_toFun := by
    have c : Continuous (fun t : I => phaseCircle t) := phaseCircle_continuous.comp continuous_subtype_val
    apply (IsQuotientMap.of_surjective_continuous phaseCircle_surjective c).continuous_iff.mpr
    exact p.continuous.congr fun t => loop_eq_of_phase p (phaseCircle_surjective _).choose_spec.symm

theorem onCircle_apply {x : X} (p : Path x x) (t : I) : onCircle p (phaseCircle t) = p t :=
  loop_eq_of_phase p (phaseCircle_surjective _).choose_spec

/-- A square of loops with equal sides gives a homotopy on the circle,
even when its seam moves. -/
theorem free_of_square {x y : X} {p : Path x x} {q : Path y y}
    (F : I × I → X) (hc : Continuous F) (hs : ∀ t, F (t,0) = F (t,1))
    (h₀ : ∀ t, F (0,t) = p t) (h₁ : ∀ t, F (1,t) = q t) :
    (onCircle p).Homotopic (onCircle q) := by
  let f (s : I) : Path (F (s,0)) (F (s,0)) := {
    toFun := fun t => F (s,t)
    continuous_toFun := hc.comp (continuous_const.prodMk continuous_id)
    source' := rfl
    target' := (hs s).symm }
  let G (v : I × Circle) := onCircle (f v.1) v.2
  have πs : Surjective (fun v : I × I => (v.1,phaseCircle v.2)) :=
    fun ⟨s,z⟩ => let ⟨t,h⟩ := phaseCircle_surjective z; ⟨(s,t),Prod.ext rfl h⟩
  have πc : Continuous (fun v : I × I => (v.1,phaseCircle v.2)) :=
    continuous_fst.prodMk (phaseCircle_continuous.comp (continuous_subtype_val.comp continuous_snd))
  have hG : Continuous G := (IsQuotientMap.of_surjective_continuous πs πc).continuous_iff.mpr
    (hc.congr fun v => (onCircle_apply (f v.1) v.2).symm)
  refine ⟨{ toFun := G, continuous_toFun := hG, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro z
    obtain ⟨t,rfl⟩ := phaseCircle_surjective z
    change onCircle (f 0) (phaseCircle t) = _
    rw [onCircle_apply,onCircle_apply]; exact h₀ t
  · intro z
    obtain ⟨t,rfl⟩ := phaseCircle_surjective z
    change onCircle (f 1) (phaseCircle t) = _
    rw [onCircle_apply,onCircle_apply]; exact h₁ t

theorem free_of_path_homotopic {x : X} {p q : Path x x} (h : p.Homotopic q) :
    (onCircle p).Homotopic (onCircle q) := by
  obtain ⟨H⟩ := h
  exact free_of_square H H.continuous (fun t => (H.source t).trans (H.target t).symm)
    H.map_zero_left H.map_one_left

/-- Sliding the basepoint along the access path removes a conjugating tail. -/
theorem free_conjugate {x y : X} (a : Path x y) (p : Path y y) :
    (onCircle ((a.trans p).trans a.symm)).Homotopic (onCircle p) := by
  let b (s : I) : Path (a s) y := (a.subpath s 1).cast rfl a.target.symm
  let f (s : I) := ((b s).trans p).trans (b s).symm
  have cb : Continuous (fun v : I × I => b v.1 v.2) :=
    a.subpath_continuous_family.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have cf : Continuous (fun v : I × I => f v.1 v.2) := Path.trans_continuous_family _
    (Path.trans_continuous_family b cb (fun _ => p) (p.continuous.comp continuous_snd)) _
    (Path.symm_continuous_family b cb)
  let q := ((Path.refl y).trans p).trans (Path.refl y)
  have h₀ (t : I) : b 0 t = a t := by simp [b]
  have h₁ (t : I) : b 1 t = y := by simp [b]
  have h : (onCircle ((a.trans p).trans a.symm)).Homotopic (onCircle q) := by
    apply free_of_square (fun v => f v.1 v.2) cf (fun s => (f s).source.trans (f s).target.symm)
    · intro t
      simp only [f,Path.trans_apply,Path.symm_apply,comp_apply,h₀]
    · intro t
      simp only [f,q,Path.trans_apply,Path.symm_apply,comp_apply,h₁,Path.refl_apply]
  exact h.trans (free_of_path_homotopic ((Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans _)))

theorem free_of_loopValue {x y : X} (a : Path x y) (p : Path y y) (q : Path x x)
    (h : Lib.DiskMeridians.loopValue ((a.trans p).trans a.symm) = Lib.DiskMeridians.loopValue q) :
    (onCircle p).Homotopic (onCircle q) := by
  have e := inv_injective h
  exact (free_conjugate a p).symm.trans (free_of_path_homotopic (Path.Homotopic.Quotient.exact
    (congrArg (fun g : FundamentalGroup X x => g.toPath) e)))

end
end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
