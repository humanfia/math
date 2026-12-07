-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homotopy/SphereFamilyDescent.lean, DifferentialGeometry/Topology/Homotopy/SphereTransport.lean, DifferentialGeometry/Topology/Homotopy/SphereClasses.lean, DifferentialGeometry/Topology/Homotopy/SphereNaturality.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Homotopy.CubeSphereProjection
import Submission.DG.Topology.Homotopy.BasepointGroup
import Submission.DG.Topology.Homotopy.BasedMap

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homotopy/SphereFamilyDescent.lean ======
section




noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {K X : Type*} [TopologicalSpace K] [TopologicalSpace X]



theorem cubeSphereProjection_prod_quotient (n : ℕ) (K : Type*) [TopologicalSpace K] :
    _root_.Topology.IsQuotientMap (Prod.map (id : K → K) (cubeSphereProjection n)) := by
  have hp : IsProperMap (Prod.map (id : K → K) (cubeSphereProjection n)) :=
    isProperMap_id.prodMap (cubeSphereProjection n).continuous.isProperMap
  exact hp.isClosedMap.isQuotientMap hp.continuous
    ((surjective_id : Surjective (id : K → K)).prodMap (cubeSphereProjection_surjective n))



def sphereFamilyDescendValue (n : ℕ)
    (F : C(K × (Fin (n + 1) → unitInterval), X)) (b : C(K, X))
    (z : K × Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) : X :=
  ((cubeInteriorSphereHomeomorph n).symm z.2).elim (b z.1) (fun u => F (z.1, u.val))


theorem sphereFamilyDescendValue_projection (n : ℕ)
    (F : C(K × (Fin (n + 1) → unitInterval), X)) (b : C(K, X))
    (hb : ∀ k v, v ∈ Cube.boundary (Fin (n + 1)) → F (k, v) = b k)
    (k : K) (v : Fin (n + 1) → unitInterval) :
    sphereFamilyDescendValue n F b (k, cubeSphereProjection n v) = F (k, v) := by
  classical
  change ((cubeInteriorSphereHomeomorph n).symm
    (cubeInteriorSphereHomeomorph n (openCollapse (cubeInterior _) v))).elim _ _ = _
  rw [Homeomorph.symm_apply_apply]
  by_cases hv : v ∈ cubeInterior (Fin (n + 1))
  · simp only [openCollapse, dite_eq_left hv, OnePoint.elim_some]
  · rw [openCollapse_of_notMem _ hv, OnePoint.elim_infty]
    exact (hb k v (by
      simpa only [cubeInterior_eq_compl_boundary, mem_compl_iff, not_not] using hv)).symm



theorem continuous_sphereFamilyDescendValue (n : ℕ)
    (F : C(K × (Fin (n + 1) → unitInterval), X)) (b : C(K, X))
    (hb : ∀ k v, v ∈ Cube.boundary (Fin (n + 1)) → F (k, v) = b k) :
    Continuous (sphereFamilyDescendValue n F b) := by
  apply (cubeSphereProjection_prod_quotient n K).continuous_iff.mpr
  apply F.continuous.congr
  intro z
  exact (sphereFamilyDescendValue_projection n F b hb z.1 z.2).symm


theorem sphereFamilyDescendValue_basepoint (n : ℕ)
    (F : C(K × (Fin (n + 1) → unitInterval), X)) (b : C(K, X)) (k : K) :
    sphereFamilyDescendValue n F b (k, cubeSphereBasepoint n) = b k := by
  change ((cubeInteriorSphereHomeomorph n).symm
    (cubeInteriorSphereHomeomorph n OnePoint.infty)).elim _ _ = _
  rw [Homeomorph.symm_apply_apply, OnePoint.elim_infty]

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/SphereFamilyDescent.lean ======

-- ====== begin DifferentialGeometry/Topology/Homotopy/SphereTransport.lean ======
section




noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X] {x y : X}


def sphereHomotopyBasepointPath (n : ℕ)
    {f : basedMappingSpace (cubeSphereBasepoint n) x}
    {g : basedMappingSpace (cubeSphereBasepoint n) y} (H : f.val.Homotopy g.val) : Path x y :=
  (H.evalAt (cubeSphereBasepoint n)).cast f.property.symm g.property.symm



theorem genLoopTransport_of_sphereHomotopy (n : ℕ)
    (Γ : GenLoop (Fin (n + 1)) X x) (Δ : GenLoop (Fin (n + 1)) X y)
    (H : (genLoopSphereHomeomorph n x Γ).val.Homotopy
      (genLoopSphereHomeomorph n y Δ).val) :
    GenLoop.Homotopic Δ (genLoopTransport n (sphereHomotopyBasepointPath n H) Γ) := by
  let F : C(unitInterval × (Fin (n + 1) → unitInterval), X) :=
    ⟨fun z => H (z.1, cubeSphereProjection n z.2),
      H.continuous.comp (continuous_fst.prodMk
        ((cubeSphereProjection n).continuous.comp continuous_snd))⟩
  apply genLoopTransport_extension_unique n (sphereHomotopyBasepointPath n H) Γ Δ F
  · intro v
    exact (H.apply_zero _).trans (genLoopSphereHomeomorph_projection n x Γ v)
  · intro v
    exact (H.apply_one _).trans (genLoopSphereHomeomorph_projection n y Δ v)
  · intro t v hv
    change H (t, cubeSphereProjection n v) = H (t, cubeSphereBasepoint n)
    rw [cubeSphereProjection_boundary n v hv]



def genLoopSphereTransportHomotopy (n : ℕ) (p : Path x y)
    (Γ : GenLoop (Fin (n + 1)) X x) :
    (genLoopSphereHomeomorph n x Γ).val.Homotopy
      (genLoopSphereHomeomorph n y (genLoopTransport n p Γ)).val := by
  let F := (cubePathHomotopy n p Γ).toContinuousMap
  have hb : ∀ t v, v ∈ Cube.boundary (Fin (n + 1)) → F (t, v) = p t :=
    cubePathHomotopy_boundary n p Γ
  refine {
    toFun := sphereFamilyDescendValue n F p.toContinuousMap
    continuous_toFun := continuous_sphereFamilyDescendValue n F p.toContinuousMap hb
    map_zero_left := ?_
    map_one_left := ?_ }
  · intro z
    obtain ⟨v, rfl⟩ := cubeSphereProjection_surjective n z
    rw [sphereFamilyDescendValue_projection n F p.toContinuousMap hb]
    exact (cubePathHomotopy n p Γ).apply_zero v |>.trans
      (genLoopSphereHomeomorph_projection n x Γ v).symm
  · intro z
    obtain ⟨v, rfl⟩ := cubeSphereProjection_surjective n z
    rw [sphereFamilyDescendValue_projection n F p.toContinuousMap hb]
    exact (genLoopSphereHomeomorph_projection n y (genLoopTransport n p Γ) v).symm



theorem genLoop_homotopic_of_sphere_free_homotopic [SimplyConnectedSpace X]
    (n : ℕ) (Γ Δ : GenLoop (Fin (n + 1)) X x)
    (h : (genLoopSphereHomeomorph n x Γ).val.Homotopic
      (genLoopSphereHomeomorph n x Δ).val) : GenLoop.Homotopic Γ Δ := by
  obtain ⟨H⟩ := h
  have ht := genLoopTransport_of_sphereHomotopy n Γ Δ H
  have hp := genLoopTransport_path_homotopic n
    (SimplyConnectedSpace.paths_homotopic (sphereHomotopyBasepointPath n H) (Path.refl x)) Γ
  exact (ht.trans (hp.trans (genLoopTransport_refl_homotopic n Γ))).symm

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/SphereTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/Homotopy/SphereClasses.lean ======
section









noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]


def homotopyGroupToFreeSphere (n : ℕ) (x : X) :
    HomotopyGroup (Fin (n + 1)) X x →
      ZerothHomotopy C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, X) :=
  Quotient.lift (fun Γ => ZerothHomotopy.mk (genLoopSphereHomeomorph n x Γ).val) (by
    intro Γ Δ h
    obtain ⟨H⟩ := (genLoopSphereHomeomorph_homotopic_iff n x Γ Δ).mpr h
    exact Quotient.sound ((homotopic_iff_joined _ _).mp ⟨H.toHomotopy⟩))

@[simp] theorem homotopyGroupToFreeSphere_mk (n : ℕ) (x : X)
    (Γ : GenLoop (Fin (n + 1)) X x) :
    homotopyGroupToFreeSphere n x ⟦Γ⟧ =
      ZerothHomotopy.mk (genLoopSphereHomeomorph n x Γ).val := rfl



theorem homotopyGroupToFreeSphere_surjective [PathConnectedSpace X] (n : ℕ) (x : X) :
    Surjective (homotopyGroupToFreeSphere n x) := by
  intro a
  induction a using ZerothHomotopy.rec with
  | mk f =>
    let y := f (cubeSphereBasepoint n)
    let Γ := (genLoopSphereHomeomorph n y).symm ⟨f, rfl⟩
    let p := PathConnectedSpace.somePath y x
    refine ⟨⟦genLoopTransport n p Γ⟧, ?_⟩
    have h : (genLoopSphereHomeomorph n y Γ).val.Homotopic
        (genLoopSphereHomeomorph n x (genLoopTransport n p Γ)).val :=
      ⟨genLoopSphereTransportHomotopy n p Γ⟩
    have hf : (genLoopSphereHomeomorph n y Γ).val = f :=
      congrArg Subtype.val ((genLoopSphereHomeomorph n y).apply_symm_apply ⟨f, rfl⟩)
    rw [hf] at h
    exact Quotient.sound ((homotopic_iff_joined _ _).mp h.symm)



theorem homotopyGroupToFreeSphere_injective [SimplyConnectedSpace X] (n : ℕ) (x : X) :
    Injective (homotopyGroupToFreeSphere n x) := by
  intro a b
  induction a using Quotient.inductionOn with
  | h Γ =>
    induction b using Quotient.inductionOn with
    | h Δ =>
      intro h
      have hj : Joined (genLoopSphereHomeomorph n x Γ).val
          (genLoopSphereHomeomorph n x Δ).val := Quotient.exact h
      exact Quotient.sound (genLoop_homotopic_of_sphere_free_homotopic n Γ Δ
        ((homotopic_iff_joined _ _).mpr hj))


def homotopyGroupFreeSphereEquiv [SimplyConnectedSpace X] (n : ℕ) (x : X) :
    HomotopyGroup (Fin (n + 1)) X x ≃
      ZerothHomotopy C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, X) :=
  Equiv.ofBijective (homotopyGroupToFreeSphere n x)
    ⟨homotopyGroupToFreeSphere_injective n x, homotopyGroupToFreeSphere_surjective n x⟩


theorem homotopyGroupToFreeSphere_one (n : ℕ) (x : X) :
    homotopyGroupToFreeSphere n x 1 = ZerothHomotopy.mk (ContinuousMap.const _ x) := by
  change ZerothHomotopy.mk (genLoopSphereHomeomorph n x GenLoop.const).val = _
  rw [genLoopSphereHomeomorph_const]


theorem homotopyGroupToFreeSphere_transport (n : ℕ) {x y : X} (p : Path x y)
    (a : HomotopyGroup (Fin (n + 1)) X x) :
    homotopyGroupToFreeSphere n y (homotopyGroupTransport n p a) =
      homotopyGroupToFreeSphere n x a := by
  induction a using Quotient.inductionOn with
  | h Γ =>
    exact Quotient.sound ((homotopic_iff_joined _ _).mp
      (show (genLoopSphereHomeomorph n x Γ).val.Homotopic
        (genLoopSphereHomeomorph n y (genLoopTransport n p Γ)).val from
          ⟨genLoopSphereTransportHomotopy n p Γ⟩).symm)

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/SphereClasses.lean ======

-- ====== begin DifferentialGeometry/Topology/Homotopy/SphereNaturality.lean ======
section




noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]



theorem genLoopSphereHomeomorph_natural (n : ℕ) (f : C(X, Y))
    (x : X) (y : Y) (hf : f x = y) (Γ : GenLoop (Fin (n + 1)) X x) :
    (genLoopSphereHomeomorph n y (genLoopBasedMap f x y hf Γ)).val =
      f.comp (genLoopSphereHomeomorph n x Γ).val := by
  ext z
  obtain ⟨v, rfl⟩ := cubeSphereProjection_surjective n z
  rw [genLoopSphereHomeomorph_projection, ContinuousMap.comp_apply,
    genLoopSphereHomeomorph_projection]
  rfl


def freeSpherePostcompose (n : ℕ) (f : C(X, Y)) :
    ZerothHomotopy C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, X) →
      ZerothHomotopy C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, Y) :=
  ZerothHomotopy.lift (fun Γ => ZerothHomotopy.mk (f.comp Γ))
    (fun {_ _} p => ZerothHomotopy.sound (p.map (continuous_postcomp f)))

@[simp] theorem freeSpherePostcompose_mk (n : ℕ) (f : C(X, Y))
    (Γ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, X)) :
    freeSpherePostcompose n f (ZerothHomotopy.mk Γ) = ZerothHomotopy.mk (f.comp Γ) := rfl


theorem homotopyGroupToFreeSphere_natural (n : ℕ) (f : C(X, Y))
    (x : X) (y : Y) (hf : f x = y) (a : HomotopyGroup (Fin (n + 1)) X x) :
    homotopyGroupToFreeSphere n y (homotopyGroupBasedMap f x y hf a) =
      freeSpherePostcompose n f (homotopyGroupToFreeSphere n x a) := by
  induction a using Quotient.inductionOn with
  | h Γ =>
    exact congrArg ZerothHomotopy.mk (genLoopSphereHomeomorph_natural n f x y hf Γ)



theorem homotopyGroupToFreeSphere_ne_constant_iff [SimplyConnectedSpace X]
    (n : ℕ) (x : X) (a : HomotopyGroup (Fin (n + 1)) X x) :
    homotopyGroupToFreeSphere n x a ≠ ZerothHomotopy.mk (ContinuousMap.const _ x) ↔ a ≠ 1 := by
  rw [← homotopyGroupToFreeSphere_one n x]
  exact not_congr (homotopyGroupToFreeSphere_injective n x).eq_iff

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/SphereNaturality.lean ======
