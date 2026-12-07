import Mathlib

open Function Set Filter
open scoped Topology

namespace Submission.Obl.Piccirillo__projectVertexStep

variable {p : ℝ}

/-- Lift a circle homeomorphism with a prescribed initial value. The lift is injective because
the inverse homeomorphism lifts to a left inverse with compatible initial values. -/
theorem exists_injective_lift (e : AddCircle p ≃ₜ AddCircle p) :
    ∃ g : ℝ → ℝ, Continuous g ∧ Injective g ∧ ∀ s, (g s : AddCircle p) = e s := by
  let q : C(ℝ, AddCircle p) := ⟨(↑), AddCircle.continuous_mk' _⟩
  have cov := AddCircle.isCoveringMap_coe p
  obtain ⟨b,hb⟩ := QuotientAddGroup.mk_surjective (e (q 0))
  obtain ⟨g,⟨hg0,hg⟩,_⟩ := cov.existsUnique_continuousMap_lifts
    ((⟨e,e.continuous⟩ : C(AddCircle p, AddCircle p)).comp q) 0 b hb
  obtain ⟨h,⟨hhb,hh⟩,_⟩ := cov.existsUnique_continuousMap_lifts
    ((⟨e.symm,e.symm.continuous⟩ : C(AddCircle p, AddCircle p)).comp q) b 0 (by change q 0 = e.symm (q b); rw [show q b = e (q 0) from hb]; simp)
  have hfg (s : ℝ) : (g s : AddCircle p) = e s := congrFun hg s
  have hfh (s : ℝ) : (h s : AddCircle p) = e.symm s := congrFun hh s
  have hleft : (h : ℝ → ℝ) ∘ g = id := by
    refine cov.eq_of_comp_eq (h.continuous.comp g.continuous) continuous_id ?_ 0 ?_
    · funext s
      exact (hfh (g s)).trans (by rw [hfg]; exact e.symm_apply_apply _)
    · change h (g 0) = 0
      rw [hg0,hhb]
  exact ⟨g,g.continuous,(show LeftInverse h g from congrFun hleft).injective,hfg⟩

variable [Fact (0 < p)]

/-- An increasing real lift of a circle bijection advances by exactly one period. -/
theorem lift_add_period {g : ℝ → ℝ} {e : AddCircle p → AddCircle p} (hc : Continuous g)
    (hm : StrictMono g) (he : Injective e) (hg : ∀ s, (g s : AddCircle p) = e s) (x : ℝ) :
    g (x+p) = g x + p := by
  have hp : 0 < p := Fact.out
  have hx : (g (x+p) : AddCircle p) = g x := by rw [hg,hg,AddCircle.coe_add_period]
  have hzero : ((g (x+p) - g x : ℝ) : AddCircle p) = 0 := by rw [AddCircle.coe_sub,hx,sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp hzero
  rw [zsmul_eq_mul] at hk
  have hpos : 0 < k := by
    have : (0:ℝ) < (k:ℝ)*p := by rw [hk]; exact sub_pos.mpr (hm (lt_add_of_pos_right _ hp))
    exact_mod_cast (pos_of_mul_pos_left this hp.le)
  by_contra hne
  have hk' : 1 < k := by
    by_contra! h
    have : k = 1 := by omega
    simp [this] at hk
    exact hne (by linarith)
  have hlt : g x + p < g (x+p) := by
    have : (1:ℝ) < k := by exact_mod_cast hk'
    nlinarith only [hk,mul_pos (sub_pos.mpr this) hp]
  obtain ⟨y,hy,heq⟩ := intermediate_value_Ioo (lt_add_of_pos_right _ hp).le hc.continuousOn
    (show g x + p ∈ Ioo (g x) (g (x+p)) from ⟨lt_add_of_pos_right _ hp,hlt⟩)
  have hxy : (y : AddCircle p) = x := he (by rw [← hg,← hg,heq,AddCircle.coe_add_period])
  exact hy.1.ne' (AddCircle.injOn_coe_Ico p x (Ioo_subset_Ico_self hy)
    ⟨le_rfl,lt_add_of_pos_right _ hp⟩ hxy)

/-- Choose the traversal of the source circle so that the real lift is increasing. -/
theorem oriented_circle_lift (e : AddCircle p ≃ₜ AddCircle p) :
    ∃ g : ℝ → ℝ, Continuous g ∧ StrictMono g ∧ (∀ s, g (s+p) = g s + p) ∧
      ((∀ s, (g s : AddCircle p) = e s) ∨ (∀ s, (g s : AddCircle p) = e (-s : ℝ))) := by
  obtain ⟨f,hc,hi,hf⟩ := exists_injective_lift e
  rcases hc.strictMono_of_inj hi with h | h
  · exact ⟨f,hc,h,lift_add_period hc h e.injective hf,Or.inl hf⟩
  · let g := fun s : ℝ => f (-s)
    have hg : StrictMono g := fun _ _ hlt => h (neg_lt_neg hlt)
    have hgc : Continuous g := hc.comp continuous_neg
    have hgf (s : ℝ) : (g s : AddCircle p) = e (-(s : AddCircle p)) := by
      simpa only [AddCircle.coe_neg] using hf (-s)
    exact ⟨g,hgc,hg,lift_add_period (e := fun x => e (-x)) hgc hg
      (e.injective.comp neg_injective) hgf,Or.inr fun s => hf (-s)⟩

end Submission.Obl.Piccirillo__projectVertexStep
