-- Adapted from this LOT tree, o011/x0328 at 6b9377e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Counts/ComponentCount.lean.
-- Adapted from o108/x0243, ComponentCount.lean at ec54978.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ActualBand.Counts.Winding

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Counts

open Function Set Topology
noncomputable section

/-- Integer-valued continuous functions give coordinates for the components. -/
structure ComponentCount (X : Type*) [TopologicalSpace X] (n : ℕ) : Prop where
  free : Module.Free ℤ C(X,ℤ)
  finite : Module.Finite ℤ C(X,ℤ)
  rank_eq : Module.finrank ℤ C(X,ℤ) = n

theorem componentCount_connected (X : Type*) [TopologicalSpace X] [ConnectedSpace X] :
    ComponentCount X 1 := by
  let x₀ : X := Classical.ofNonempty
  let ev : C(X,ℤ) →ₗ[ℤ] ℤ := AddMonoidHom.toIntLinearMap {
    toFun := fun f => f x₀
    map_zero' := rfl
    map_add' _ _ := rfl }
  have h (f : C(X,ℤ)) (x) : f x = f x₀ :=
    (isPreconnected_range f.continuous).subsingleton (mem_range_self x) (mem_range_self x₀)
  let e := LinearEquiv.ofBijective ev (show Bijective ev from
    ⟨fun f g eq => ContinuousMap.ext fun x => (h f x).trans (eq.trans (h g x).symm),
     fun z => ⟨ContinuousMap.const X z,rfl⟩⟩)
  exact ⟨Module.Free.of_equiv e.symm,Module.Finite.equiv e.symm,by simp [e.finrank_eq]⟩

theorem hasLifts_contractible (X : Type*) [TopologicalSpace X] [ContractibleSpace X] :
    HasLifts X := by
  intro f
  obtain ⟨x,⟨H⟩⟩ := id_nullhomotopic X
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk_surjective (f x)
  let K := f.comp H.symm.toContinuousMap
  let cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have initial (v : X) : K (0,v) = ((a : ℝ) : Turns) := by
    change f (H.symm (0,v)) = _
    rw [H.symm.apply_zero]
    exact ha.symm
  let L := cov.liftHomotopy K (ContinuousMap.const X a) initial
  refine ⟨⟨fun v => L (1,v),L.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    ContinuousMap.ext fun v => ?_⟩
  change ((L (1,v) : ℝ) : Turns) = f v
  have l : ((L (1,v) : ℝ) : Turns) = K (1,v) := congr_fun (cov.liftHomotopy_lifts ..) (1,v)
  exact l.trans (congrArg f (H.symm.apply_one v))

/-- Parametrize a closed piece of a subspace by compact charts with disjoint images. -/
def chartsOn {T X : Type*} [TopologicalSpace T] [CompactSpace T] [TopologicalSpace X] [T2Space X]
    {S : Set X} (D : Set S) (F : T → X) (cont : Continuous F) (inj : Injective F)
    (inside : ∀ t, F t ∈ S) (cover : ∀ p : S, p ∈ D ↔ p.val ∈ range F) : T ≃ₜ D := by
  let g (t) : D := ⟨⟨F t,inside t⟩,(cover _).mpr (mem_range_self t)⟩
  have cg : Continuous g := (cont.subtype_mk inside).subtype_mk (fun t => (g t).property)
  have bij : Bijective g := by
    refine ⟨fun x y eq => inj (congrArg (fun p : D => p.val.val) eq),fun p => ?_⟩
    obtain ⟨t,ht⟩ := (cover _).mp p.property
    exact ⟨t,Subtype.ext (Subtype.ext ht)⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g bij) cg

section Charts

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {T : ι → Type*}
  [∀ i, TopologicalSpace (T i)] (e : (Σ i, T i) ≃ₜ X)

include e

theorem componentCount_charts [Fintype ι] [∀ i, ConnectedSpace (T i)] :
    ComponentCount X (Fintype.card ι) := by
  let x₀ (i) : T i := Classical.ofNonempty
  let ev : C(X,ℤ) →ₗ[ℤ] (ι → ℤ) := AddMonoidHom.toIntLinearMap {
    toFun := fun f i => f (e ⟨i,x₀ i⟩)
    map_zero' := rfl
    map_add' _ _ := rfl }
  have h (f : C(X,ℤ)) (i) (x : T i) :
      f (e ⟨i,x⟩) = f (e ⟨i,x₀ i⟩) :=
    (isPreconnected_range (f.continuous.comp (e.continuous.comp continuous_sigmaMk))).subsingleton
      (mem_range_self x) (mem_range_self (x₀ i))
  let E := LinearEquiv.ofBijective ev (show Bijective ev by
    constructor
    · intro f g eq
      ext x
      obtain ⟨⟨i,y⟩,rfl⟩ := e.surjective x
      exact (h f i y).trans ((congr_fun eq i).trans (h g i y).symm)
    · intro g
      let k : C(Σ i,T i,ℤ) := ⟨fun x => g x.1,continuous_sigma_iff.mpr fun i => (continuous_const : Continuous (fun _ : T i => g i))⟩
      refine ⟨k.comp ⟨e.symm,e.symm.continuous⟩,funext fun i => ?_⟩
      change g (e.symm (e ⟨i,x₀ i⟩)).1 = g i
      rw [e.symm_apply_apply])
  exact ⟨Module.Free.of_equiv E.symm,Module.Finite.equiv E.symm,E.finrank_eq.trans (Module.finrank_pi ℤ)⟩

theorem hasLifts_charts (h : ∀ i, HasLifts (T i)) : HasLifts X := by
  intro f
  let F (i) : C(T i,Turns) := ⟨fun x => f (e ⟨i,x⟩),f.continuous.comp (e.continuous.comp continuous_sigmaMk)⟩
  choose g hg using fun i => h i (F i)
  let G : C(Σ i,T i,ℝ) := ⟨fun x => g x.1 x.2,continuous_sigma_iff.mpr fun i => (g i).continuous⟩
  refine ⟨G.comp ⟨e.symm,e.symm.continuous⟩,ContinuousMap.ext fun x => ?_⟩
  obtain ⟨⟨i,y⟩,rfl⟩ := e.surjective x
  change ((G (e.symm (e ⟨i,y⟩)) : ℝ) : Turns) = f (e ⟨i,y⟩)
  rw [e.symm_apply_apply]
  exact DFunLike.congr_fun (hg i) y

end Charts

theorem ClosedPair.count {X : Type*} [TopologicalSpace X] [NormalSpace X] (P : ClosedPair X)
    {a b k s : ℕ} (ca : ComponentCount P.A a) (cb : ComponentCount P.B b)
    (ck : ComponentCount P.overlap k) (cs : ComponentCount X s)
    (lA : HasLifts P.A) (lB : HasLifts P.B) :
    Module.finrank ℤ (Winding X) + (a+b) = k+s := by
  let _ := ca.free
  let _ := ca.finite
  let _ := cb.free
  let _ := cb.finite
  let _ := ck.finite
  simpa only [ca.rank_eq,cb.rank_eq,ck.rank_eq,cs.rank_eq] using P.winding_count lA lB

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.SpatialBands.Counts
