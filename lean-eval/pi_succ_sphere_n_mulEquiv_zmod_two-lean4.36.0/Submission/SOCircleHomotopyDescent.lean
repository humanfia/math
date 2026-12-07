import Mathlib
import Submission.SOStableCompleteness

/-!
# Descending closed loop homotopies to the additive circle

A homotopy of interval-parametrized loops whose two endpoint tracks agree
factors jointly continuously through the quotient which identifies the
endpoints of the interval.  This is the topological input needed before a
closed `SO(m)` homotopy can be extended radially over Cartesian circle
coordinates.
-/

noncomputable section

namespace Submission

open Set Function Topology
open scoped unitInterval

set_option autoImplicit false

private def endpointIccToI (u : Set.Icc (0 : ℝ) (0 + 1)) : I :=
  ⟨u, by simpa using u.2⟩

private theorem continuous_endpointIccToI : Continuous endpointIccToI :=
  Continuous.subtype_mk continuous_subtype_val _

private theorem homeoIccQuot_coe_of_mem_Ico (x : ℝ)
    (hx : x ∈ Set.Ico (0 : ℝ) (0 + 1)) :
    AddCircle.homeoIccQuot (1 : ℝ) 0 (x : AddCircle (1 : ℝ)) =
      Quot.mk (AddCircle.EndpointIdent (1 : ℝ) 0)
        ⟨x, Set.Ico_subset_Icc_self hx⟩ := by
  change AddCircle.equivIccQuot (1 : ℝ) 0
      (x : AddCircle (1 : ℝ)) = _
  have h := congrFun
    (AddCircle.equivIccQuot_comp_mk_eq_toIcoMod (p := (1 : ℝ)) (a := 0)) x
  have hmod : toIcoMod (show (0 : ℝ) < 1 by norm_num) 0 x = x :=
    (toIcoMod_eq_self (show (0 : ℝ) < 1 by norm_num)).mpr hx
  calc
    AddCircle.equivIccQuot (1 : ℝ) 0 (x : AddCircle (1 : ℝ)) =
        Quot.mk (AddCircle.EndpointIdent (1 : ℝ) 0)
          ⟨toIcoMod (show (0 : ℝ) < 1 by norm_num) 0 x,
            Set.Ico_subset_Icc_self (toIcoMod_mem_Ico _ _ x)⟩ := by
      simpa using h
    _ = Quot.mk (AddCircle.EndpointIdent (1 : ℝ) 0)
          ⟨x, Set.Ico_subset_Icc_self hx⟩ := by
      congr 1
      exact Subtype.ext hmod

/-- Jointly continuous descent of a closed interval homotopy to
`I × AddCircle 1`. -/
def closedHomotopyOnAddCircle
    {Y : Type*} [TopologicalSpace Y]
    {f g : C(I, Y)} (H : ContinuousMap.Homotopy f g)
    (hclosed : ∀ s : I, H (s, 0) = H (s, 1)) :
    C(I × AddCircle (1 : ℝ), Y) := by
  let qfun : I × Quot (AddCircle.EndpointIdent (1 : ℝ) 0) → Y :=
    fun p => Quot.liftOn p.2 (fun u => H (p.1, endpointIccToI u)) (by
      intro a b hab
      cases hab
      simpa [endpointIccToI] using hclosed p.1)
  have hqfun : Continuous qfun := by
    apply isQuotientMap_quot_mk.continuous_lift_prod_right (g := qfun)
    have hraw : Continuous fun p : I × Set.Icc (0 : ℝ) (0 + 1) =>
        H (p.1, endpointIccToI p.2) :=
      H.continuous.comp (continuous_fst.prodMk
        (continuous_endpointIccToI.comp continuous_snd))
    simpa [qfun] using hraw
  exact ⟨fun p => qfun (p.1,
      AddCircle.homeoIccQuot (1 : ℝ) 0 p.2),
    hqfun.comp (continuous_fst.prodMk
      ((AddCircle.homeoIccQuot (1 : ℝ) 0).continuous.comp continuous_snd))⟩

theorem closedHomotopyOnAddCircle_coe
    {Y : Type*} [TopologicalSpace Y]
    {f g : C(I, Y)} (H : ContinuousMap.Homotopy f g)
    (hclosed : ∀ s : I, H (s, 0) = H (s, 1))
    (s u : I) :
    closedHomotopyOnAddCircle H hclosed (s, ((u : ℝ) : AddCircle (1 : ℝ))) =
      H (s, u) := by
  by_cases hu : (u : ℝ) = 1
  · have hu' : u = (1 : I) := Subtype.ext hu
    subst u
    have hcircle : ((((1 : I) : ℝ) : AddCircle (1 : ℝ))) =
        ((((0 : I) : ℝ) : AddCircle (1 : ℝ))) := by
      simpa using (AddCircle.coe_add_period (1 : ℝ) (0 : ℝ))
    rw [hcircle]
    simp only [closedHomotopyOnAddCircle, ContinuousMap.coe_mk]
    have hq := homeoIccQuot_coe_of_mem_Ico 0 (by norm_num)
    rw [show AddCircle.homeoIccQuot (1 : ℝ) 0
        ((((0 : I) : ℝ) : AddCircle (1 : ℝ))) =
          Quot.mk (AddCircle.EndpointIdent (1 : ℝ) 0)
            ⟨(0 : ℝ), Set.Ico_subset_Icc_self
              (show (0 : ℝ) ∈ Set.Ico 0 (0 + 1) by norm_num)⟩ by
        simpa using hq]
    change H (s, (0 : I)) = H (s, (1 : I))
    exact hclosed s
  · have huIco : (u : ℝ) ∈ Set.Ico 0 (0 + 1) :=
      ⟨u.2.1, by simpa using lt_of_le_of_ne u.2.2 hu⟩
    simp only [closedHomotopyOnAddCircle, ContinuousMap.coe_mk]
    rw [homeoIccQuot_coe_of_mem_Ico (u : ℝ) huIco]
    rfl

end Submission
