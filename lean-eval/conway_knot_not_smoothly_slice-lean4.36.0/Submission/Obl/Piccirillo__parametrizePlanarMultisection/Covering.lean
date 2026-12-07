import Submission.Lib.BandWordCover

namespace Submission.Obl.Piccirillo__parametrizePlanarMultisection

open Submission.Lib.BandWordCover Set Function Filter Topology
open scoped Topology ContDiff

/-- The sheets over a specified part of the base disk. -/
abbrev Sheets (S : Set (ℂ × ℂ)) (B : Set ℂ) :=
  {u : B × ℂ // u.2 ∈ fiber S u.1.val}

/-- Projection of the restricted multisection onto its base. -/
def forgetSheet {S : Set (ℂ × ℂ)} {B : Set ℂ} (u : Sheets S B) : B := u.val.1

/-- Over any set of regular values the graph atlas gives an ordinary
topological covering. The base can include points of the outer circle. -/
theorem regular_covering {n : ℕ} {S : Set (ℂ × ℂ)} {B : Set ℂ}
    (bound : ∀ z ∈ B, ‖z‖ ≤ 1) (graphs : ∀ z ∈ B, GraphsAt n S z) :
    IsCoveringMap (forgetSheet (S := S) (B := B)) := by
  classical
  intro z
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Fin n)
  obtain ⟨O,f,oo,zo,cf,charts⟩ := graphs z z.property
  let U : Set B := Subtype.val ⁻¹' O
  let W : Set (Sheets S B) := forgetSheet ⁻¹' U
  have op : IsOpen U := oo.preimage continuous_subtype_val
  have proj : Continuous (forgetSheet (S := S) (B := B)) := continuous_fst.comp continuous_subtype_val
  refine ⟨inferInstance, U, zo, op, op.preimage proj, ?_⟩
  let p (w : W) := w.val.val.1.val
  let q (w : W) := w.val.val.2
  have cp : Continuous p := continuous_subtype_val.comp (proj.comp continuous_subtype_val)
  have cq : Continuous q := continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have ch (w : W) := charts (p w) w.property (bound (p w) w.val.val.1.property)
  have enumerates (w : W) : ∃ i, f i (p w) = q w := by
    have hm : q w ∈ fiber S (p w) := w.val.property
    rwa [(ch w).2] at hm
  choose label hl using enumerates
  have cl : Continuous label := by
    rw [continuous_iff_continuousAt]
    intro w
    have avoid : ∀ᶠ v in 𝓝 w, ∀ i, i ≠ label w → f i (p v) ≠ q v := by
      apply eventually_all.mpr
      intro i
      by_cases hi : i = label w
      · exact .of_forall fun _ h => (h hi).elim
      · have ne : f i (p w) ≠ q w := fun e => hi ((ch w).1 (e.trans (hl w).symm))
        have c : ContinuousAt (f i ∘ p) w :=
          ((cf i).continuousOn.continuousAt (oo.mem_nhds (show p w ∈ O from w.property))).comp cp.continuousAt
        exact ((c.ne_iff_eventually_ne cq.continuousAt).mp ne).mono (fun _ h _ => h)
    apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [avoid] with v hv
    exact by_contra fun ne => hv (label v) ne (hl v)
  let mk (t : U × Fin n) : W :=
    ⟨⟨(t.1.val, f t.2 t.1.val.val), by
        change f t.2 t.1.val.val ∈ fiber S t.1.val.val
        rw [(charts _ t.1.property (bound _ t.1.val.property)).2]
        exact mem_range_self t.2⟩,t.1.property⟩
  let e : W ≃ U × Fin n := {
    toFun w := (⟨forgetSheet w.val,w.property⟩,label w)
    invFun := mk
    left_inv w := Subtype.ext (Subtype.ext (Prod.ext rfl (hl w)))
    right_inv t := Prod.ext rfl ((ch (mk t)).1 (hl (mk t))) }
  refine ⟨⟨e, ?_, ?_⟩, fun _ => rfl⟩
  · exact ((proj.comp continuous_subtype_val).subtype_mk _).prodMk cl
  · let b (u : U) := u.val.val
    have cb : Continuous b := continuous_subtype_val.comp continuous_subtype_val
    have cg (i : Fin n) : Continuous (fun u : U => f i (b u)) :=
      (cf i).continuousOn.comp_continuous cb (fun u => u.property)
    have field : Continuous (fun t : U × Fin n => f t.2 (b t.1)) := by
      rw [continuous_iff_continuousAt]
      intro t
      apply ((cg t.2).comp continuous_fst).continuousAt.congr_of_eventuallyEq
      have ev : ∀ᶠ s : U × Fin n in 𝓝 t, s.2 = t.2 :=
        continuous_snd.continuousAt (isOpen_discrete _ |>.mem_nhds (mem_singleton t.2))
      exact ev.mono (fun _ h => by simp only [comp_apply,h])
    exact ((((continuous_subtype_val.comp continuous_fst).prodMk field).subtype_mk _).subtype_mk _)

/-- Continuation of all sheets along a family of regular paths. Two lifts
of the same path agree at one time exactly when they agree at every time. -/
theorem continue_sheets {A : Type*} [TopologicalSpace A] {n : ℕ} {S : Set (ℂ × ℂ)} {B : Set ℂ}
    (bound : ∀ z ∈ B, ‖z‖ ≤ 1) (graphs : ∀ z ∈ B, GraphsAt n S z)
    (H : C(unitInterval × A, B)) (q₀ : C(A, ℂ)) (start : ∀ a, q₀ a ∈ fiber S (H (0,a))) :
    ∃ q : C(unitInterval × A, ℂ), (∀ t a, q (t,a) ∈ fiber S (H (t,a))) ∧
      (∀ a, q (0,a) = q₀ a) ∧
      ∀ (a : A) (u : C(unitInterval, ℂ)), (∀ t, u t ∈ fiber S (H (t,a))) →
        ∀ s, q (s,a) = u s → ∀ t, q (t,a) = u t := by
  let cov := regular_covering bound graphs
  let v : C(A, Sheets S B) := ⟨fun a => ⟨(H (0,a), q₀ a), start a⟩,
    ((H.continuous.comp (continuous_const.prodMk continuous_id)).prodMk q₀.continuous).subtype_mk _⟩
  let lift := cov.liftHomotopy H v (fun _ => rfl)
  have proj (t : unitInterval) (a : A) : forgetSheet (lift (t,a)) = H (t,a) :=
    congrFun (cov.liftHomotopy_lifts H v (fun _ => rfl)) (t,a)
  let q : C(unitInterval × A, ℂ) := ⟨fun t => (lift t).val.2,
    continuous_snd.comp (continuous_subtype_val.comp lift.continuous)⟩
  refine ⟨q, fun t a => (proj t a) ▸ (lift (t,a)).property,
    fun a => congrArg (fun w : Sheets S B => w.val.2) (cov.liftHomotopy_zero H v _ a), ?_⟩
  intro a u hu s hs
  let g : C(unitInterval, Sheets S B) := ⟨fun t => ⟨(H (t,a), u t), hu t⟩,
    ((H.continuous.comp (continuous_id.prodMk continuous_const)).prodMk u.continuous).subtype_mk _⟩
  let f (t : unitInterval) := lift (t,a)
  have eq := cov.eq_of_comp_eq (g₁ := f) (g₂ := g)
    (lift.continuous.comp (continuous_id.prodMk continuous_const)) g.continuous (funext (proj · a))
    s (Subtype.ext (Prod.ext (proj s a) hs))
  exact fun t => congrArg (fun w : Sheets S B => w.val.2) (congrFun eq t)

end Submission.Obl.Piccirillo__parametrizePlanarMultisection
