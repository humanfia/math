-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, BorelLift.lean.
-- Adapted from this LOT tree, o060/x0148 at 5fd0472, BorelLift.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.BorelCoordinates

/-! Lifting equivariant functions and compact isolating blocks to finite Borel spaces. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.ProjectiveCell.BorelLift

open Set Topology BorelCoordinates

variable {E E' V V' W P T : Type*} [TopologicalSpace E] [TopologicalSpace E']
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V']
  [NormedAddCommGroup W] [NormedSpace ℂ W] [TopologicalSpace P] [TopologicalSpace T]

abbrev Space (E V W : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] := E × borelBundle V W

def rotate (c : ℂ) (x : E × V) := (x.1,c • x.2)

variable (E V W) in
def project : C((E × V) × AuxSphere W,Space E V W) :=
  ((ContinuousMap.id E).prodMap (unitMap V W)).comp
    ⟨Homeomorph.prodAssoc E V (AuxSphere W),(Homeomorph.prodAssoc E V (AuxSphere W)).continuous⟩

theorem project_open : IsOpenQuotientMap (project E V W) :=
  (IsOpenQuotientMap.id.prodMap unitMap_open).comp (Homeomorph.prodAssoc E V (AuxSphere W)).isOpenQuotientMap

theorem project_eq {x y : (E × V) × AuxSphere W} :
    project E V W x = project E V W y ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ rotate c y.1 = x.1 ∧ c • y.2.val = x.2.val := by
  change (x.1.1,unitMap V W (x.1.2,x.2)) = (y.1.1,unitMap V W (y.1.2,y.2)) ↔ _
  rw [Prod.mk.injEq,unitMap_eq]
  exact ⟨fun ⟨h,c,hc,hy,hw⟩ => ⟨c,hc,Prod.ext h.symm hy,hw⟩,
    fun ⟨c,hc,h,hw⟩ => ⟨(congrArg Prod.fst h).symm,c,hc,congrArg Prod.snd h,hw⟩⟩

/-- An external parameter is carried unchanged by the quotient. -/
private abbrev quotient := Prod.map (id : P → P) (project E V W)

private theorem quotient_open : IsOpenQuotientMap (quotient (P := P) (E := E) (V := V) (W := W)) :=
  IsOpenQuotientMap.id.prodMap project_open

variable (W) in
def lift (F : C(P × (E × V),E' × V'))
    (hF : ∀ p (c : ℂ), ‖c‖ = 1 → ∀ x, F (p,rotate c x) = rotate c (F (p,x))) :
    C(P × Space E V W,Space E' V' W) := by
  let f : C(P × ((E × V) × AuxSphere W),Space E' V' W) :=
    (project E' V' W).comp ((F.comp (ContinuousMap.fst.prodMk (ContinuousMap.fst.comp .snd))).prodMk
      (ContinuousMap.snd.comp .snd))
  apply descend quotient quotient_open.isQuotientMap f
  intro x y h
  have hp := congrArg (fun z : P × Space E V W => z.1) h
  have hs := congrArg (fun z : P × Space E V W => z.2) h
  obtain ⟨c,hc,he,hw⟩ := project_eq.mp hs
  apply project_eq.mpr
  refine ⟨c,hc,?_,hw⟩
  change rotate c (F (y.1,y.2.1)) = F (x.1,x.2.1)
  rw [← hF y.1 c hc,he,show y.1 = x.1 from hp.symm]

theorem lift_project (F : C(P × (E × V),E' × V')) (hF) (p : P) (x : E × V) (w : AuxSphere W) :
    lift W F hF (p,project E V W (x,w)) = project E' V' W (F (p,x),w) := by
  unfold lift
  exact descend_eq _ _ _ _ (p,(x,w))

variable (W) in
def observe (f : C(P × (E × V),T)) (hf : ∀ p (c : ℂ), ‖c‖ = 1 → ∀ x, f (p,rotate c x) = f (p,x)) :
    C(P × Space E V W,T) := by
  let g : C(P × ((E × V) × AuxSphere W),T) := f.comp (ContinuousMap.fst.prodMk (ContinuousMap.fst.comp .snd))
  apply descend quotient quotient_open.isQuotientMap g
  intro x y h
  have hp := congrArg (fun z : P × Space E V W => z.1) h
  obtain ⟨c,hc,he,_⟩ := project_eq.mp (congrArg (fun z : P × Space E V W => z.2) h)
  change f (x.1,x.2.1) = f (y.1,y.2.1)
  rw [← he,show x.1 = y.1 from hp,hf _ _ hc]

theorem observe_project (f : C(P × (E × V),T)) (hf) (p : P) (x : E × V) (w : AuxSphere W) :
    observe W f hf (p,project E V W (x,w)) = f (p,x) := by
  unfold observe
  exact descend_eq _ _ _ _ (p,(x,w))

variable (W) in
def block (K : Set (E × V)) : Set (Space E V W) := project E V W '' (K ×ˢ univ)

theorem project_mem {K : Set (E × V)} (hK : ∀ c : ℂ, ‖c‖ = 1 → ∀ x ∈ K, rotate c x ∈ K)
    (x : E × V) (w : AuxSphere W) : project E V W (x,w) ∈ block W K ↔ x ∈ K := by
  refine ⟨?_,fun hx => ⟨(x,w),⟨hx,trivial⟩,rfl⟩⟩
  rintro ⟨y,hy,he⟩
  obtain ⟨c,hc,hr,_⟩ := project_eq.mp he.symm
  rw [← show rotate c y.1 = x from hr]
  exact hK c hc y.1 hy.1

theorem block_compact [CompactSpace (AuxSphere W)] {K : Set (E × V)} (hK : IsCompact K) :
    IsCompact (block W K) := (hK.prod isCompact_univ).image (project E V W).continuous

theorem block_closed {K : Set (E × V)} (hc : IsClosed K)
    (hK : ∀ c : ℂ, ‖c‖ = 1 → ∀ x ∈ K, rotate c x ∈ K) : IsClosed (block W K) := by
  apply project_open.isQuotientMap.isClosed_preimage.mp
  have he : project E V W ⁻¹' block W K = Prod.fst ⁻¹' K := by
    ext x; exact project_mem hK x.1 x.2
  rw [he]
  exact hc.preimage continuous_fst

theorem project_interior {K : Set (E × V)} {x : E × V} (hx : x ∈ interior K) (w : AuxSphere W) :
    project E V W (x,w) ∈ interior (block W K) := by
  apply interior_maximal (image_mono (Set.prod_mono_left (t := (univ : Set (AuxSphere W))) interior_subset))
    (project_open.isOpenMap _ (isOpen_interior.prod isOpen_univ))
  exact ⟨(x,w),⟨hx,trivial⟩,rfl⟩

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.ProjectiveCell.BorelLift
