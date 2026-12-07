-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/CylinderModel/CylinderIsotopy.lean.
-- Adapted from this LOT tree, o014/x0025 at 8c24416, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CylinderIsotopy.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel.EquivariantIncrements
import Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel.CoverCoordinates
import Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel.CylinderPacking

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel.CylinderLocalization

open Set Function Filter
open scoped Topology
open Submission.Obl.Piccirillo__nestedBallAnnulusChart

/-- A time-parametrized ambient motion on the longitudinal cover. -/
structure CoverMotion where
  map : ℝ → Cover Plane ≃ₜ Cover Plane
  continuous : Continuous (fun p : ℝ × Cover Plane => map p.1 p.2)
  continuous_inv : Continuous (fun p : ℝ × Cover Plane => (map p.1).symm p.2)
  deck : ∀ t (n : ℤ) x, map t (moveOrigin (n:ℝ) x) = moveOrigin (n:ℝ) (map t x)

theorem CoverMotion.deck_symm (H : CoverMotion) (t : ℝ) (n : ℤ) (x : Cover Plane) :
    (H.map t).symm (moveOrigin (n:ℝ) x) = moveOrigin (n:ℝ) ((H.map t).symm x) :=
  (H.map t).symm_apply_eq.mpr (by rw [H.deck,(H.map t).apply_symm_apply])

private def cubeBundle (H : CoverMotion) (φ : Cover Plane ≃ₜ E) : Q ≃ₜ Q where
  toFun p := (p.1,φ (H.map p.1 (φ.symm p.2)))
  invFun p := (p.1,φ ((H.map p.1).symm (φ.symm p.2)))
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk (φ.continuous.comp
    (H.continuous.comp (continuous_fst.prodMk (φ.symm.continuous.comp continuous_snd))))
  continuous_invFun := continuous_fst.prodMk (φ.continuous.comp
    (H.continuous_inv.comp (continuous_fst.prodMk (φ.symm.continuous.comp continuous_snd))))

private theorem family_periodic {B : ℝ} (pos : 0 < B) (f : ℝ → Cover Plane ≃ₜ Cover Plane)
    (per : ∀ t (n : ℤ) x, f t (moveOrigin (n:ℝ) x) = moveOrigin (n:ℝ) (f t x)) :
    Along (fun p : Q => (p.1,flatten B pos (f p.1 ((flatten B pos).symm p.2)))) 0 := by
  intro n p
  apply Prod.ext
  · rfl
  · change flatten B pos (f p.1 ((flatten B pos).symm (p.2+Pi.single 0 (n:ℝ)))) = _
    rw [flatten_inverse_add,per,flatten_add]
    rfl

/-- Near the identity time a motion on the longitudinal cover agrees,
after projection, with a compact ambient cylinder map all along a compact
marked family. No bound on its displacement away from this family is
needed. -/
theorem compact_model_at_zero (H : CoverMotion) (zero : ∀ x, H.map 0 x = x)
    {K : Set (Cover Plane)} (hc : IsCompact K) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ (g : Cylinder Plane ≃ₜ Cylinder Plane) (L : Set (Cylinder Plane)),
      IsCompact L ∧ EqOn g id Lᶜ ∧
      ∀ x ∈ K, x.1 ∈ Icc (0:ℝ) 1 → g (project x) = project (H.map t x) := by
  obtain ⟨B,pos,sub⟩ := normalize_transverse hc
  let φ := flatten B pos
  let a := Family.ofHomeo (cubeBundle H φ) (fun _ => rfl)
  have ha : a.Based := fun x => by
    change (0,φ (H.map 0 (φ.symm x))) = (0,x)
    rw [zero,φ.apply_symm_apply]
  have per : a.PeriodicIn 0 :=
    ⟨family_periodic pos H.map H.deck,family_periodic pos (fun t => (H.map t).symm) H.deck_symm⟩
  have sub' : ∀ v ∈ φ '' K, v 1 ∈ Ico (0:ℝ) (1/4) ∧ v 2 ∈ Ico (0:ℝ) (1/4) := by
    rintro _ ⟨x,hx,rfl⟩
    exact sub x hx
  filter_upwards [equivariant_small_increment a ha per (hc.image φ.continuous) sub'
    (by norm_num : 0 < (1/32:ℝ))] with t model
  obtain ⟨v,dist,comm,act⟩ := model
  let f := φ.trans (v.trans φ.symm)
  have rc : RadialControl f := by
    apply RadialControl.of_bounded (D := max (1/32) (8*B*(1/32)))
    intro x
    change ‖φ.symm (v (φ x)) - x‖ ≤ _
    have h : ‖φ.symm (v (φ x)) - φ.symm (φ x)‖ ≤ _ := unflatten_bound B pos (dist (φ x))
    rwa [φ.symm_apply_apply] at h
  have small (x : Cover Plane) : |(f x).1-x.1| ≤ 1/32 :=
    (norm_le_pi_norm (v (φ x)-φ x) 0).trans (dist _)
  have deck (x : Cover Plane) : f (moveOrigin 1 x) = moveOrigin 1 (f x) := by
    change φ.symm (v (flatten B pos (moveOrigin 1 x))) = _
    rw [show (1:ℝ) = ((1:ℤ):ℝ) from rfl,flatten_add,comm,flatten_inverse_add]
    rfl
  obtain ⟨g,L,hL,gf,ge⟩ := compact_model_on_period f rc small deck hc
  refine ⟨g,L,hL,gf,fun x hx ht => (ge _ hx ht).trans (congrArg project ?_)⟩
  change φ.symm (v (φ x)) = _
  rw [act (φ x) (mem_image_of_mem _ hx)]
  change φ.symm (φ (H.map t (φ.symm (φ x)))) = _
  rw [φ.symm_apply_apply,φ.symm_apply_apply]

theorem project_move_int (n : ℤ) (x : Cover Plane) : project (moveOrigin (n:ℝ) x) = project x := by
  rw [moveOrigin_apply]
  apply Prod.ext
  · change ((↑(x.1+(n:ℝ))) : AddCircle (1:ℝ)) = ↑x.1
    rw [AddCircle.coe_add,show ((n:ℝ) : AddCircle (1:ℝ)) = 0 from (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨n,by simp⟩,add_zero]
  · rfl

private theorem compact_at_zero (H : CoverMotion) (zero : ∀ x, H.map 0 x = x)
    {K : Set (Cover Plane)} (hc : IsCompact K) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ (g : Cylinder Plane ≃ₜ Cylinder Plane) (L : Set (Cylinder Plane)),
      IsCompact L ∧ EqOn g id Lᶜ ∧ ∀ x ∈ K, g (project x) = project (H.map t x) := by
  let W := Icc (0:ℝ) 1 ×ˢ (Prod.snd '' K)
  have hw : IsCompact W := isCompact_Icc.prod (hc.image continuous_snd)
  filter_upwards [compact_model_at_zero H zero hw] with t m
  obtain ⟨g,L,hL,gf,ge⟩ := m
  refine ⟨g,L,hL,gf,fun x hx => ?_⟩
  let n := -⌊x.1⌋
  let y := moveOrigin (n:ℝ) x
  have h0 : y.1 ∈ Icc (0:ℝ) 1 := by
    change x.1+(n:ℝ) ∈ Icc (0:ℝ) 1
    dsimp [n]; push_cast; constructor <;> linarith [Int.floor_le x.1,Int.lt_floor_add_one x.1]
  have eq : g (project y) = project (H.map t y) := ge y ⟨h0,⟨x,hx,by simp [y]⟩⟩ h0
  simpa only [y,project_move_int,H.deck] using eq

/-- Rebase the time parameter at a chosen slice. -/
def CoverMotion.increment (H : CoverMotion) (s : ℝ) : CoverMotion where
  map t := (H.map s).symm.trans (H.map (s+t))
  continuous := H.continuous.comp ((continuous_const.add continuous_fst).prodMk
    ((H.map s).symm.continuous.comp continuous_snd))
  continuous_inv := (H.map s).continuous.comp (H.continuous_inv.comp
    ((continuous_const.add continuous_fst).prodMk continuous_snd))
  deck t n x := by simp only [Homeomorph.trans_apply,H.deck_symm,H.deck]

/-- A lifted cylinder isotopy has a compactly supported endpoint model
on every compact set of the longitudinal cover, even when the mark
contains lifts of a complete longitude. -/
theorem compact_lifted_endpoint (H : CoverMotion) {K : Set (Cover Plane)} (hc : IsCompact K)
    (a b : ℝ) : ∃ (g : Cylinder Plane ≃ₜ Cylinder Plane) (L : Set (Cylinder Plane)), IsCompact L ∧
      EqOn g id Lᶜ ∧ ∀ x ∈ K, g (project (H.map a x)) = project (H.map b x) := by
  let R (s t : ℝ) := ∃ (g : Cylinder Plane ≃ₜ Cylinder Plane) (L : Set (Cylinder Plane)), IsCompact L ∧
    EqOn g id Lᶜ ∧ ∀ x ∈ K, g (project (H.map s x)) = project (H.map t x)
  have sym {s t : ℝ} : R s t → R t s := by
    rintro ⟨g,L,hL,fix,move⟩
    exact ⟨g.symm,L,hL,fun x hx => g.symm_apply_eq.mpr (fix hx).symm,
      fun x hx => g.symm_apply_eq.mpr (move x hx).symm⟩
  apply PreconnectedSpace.induction₂' R _ _ a b
  · intro s
    let I := H.increment s
    have start (x) : I.map 0 x = x := by simp [I,CoverMotion.increment]
    have near : Tendsto (fun t : ℝ => t-s) (𝓝 s) (𝓝 0) := by
      simpa using (continuousAt_id (x := s)).sub_const s
    filter_upwards [near.eventually (compact_at_zero I start (hc.image (H.map s).continuous))] with t ht
    obtain ⟨g,L,hL,gf,ge⟩ := ht
    have h : R s t := ⟨g,L,hL,gf,fun x hx => by
      simpa [I,CoverMotion.increment] using ge _ (mem_image_of_mem (H.map s) hx)⟩
    exact ⟨h,sym h⟩
  · refine ⟨?_⟩
    rintro a b c ⟨g,D,hD,gf,ge⟩ ⟨j,S,hS,jf,je⟩
    refine ⟨g.trans j,D∪S,hD.union hS,fun x hx => ?_,fun x hx => (congrArg j (ge x hx)).trans (je x hx)⟩
    change j (g x) = x
    rw [gf (fun hd => hx (Or.inl hd)),id_eq,jf (fun hs => hx (Or.inr hs)),id_eq]


end Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel.CylinderLocalization
