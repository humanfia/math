-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/SimplicialApproximation.lean, DifferentialGeometry/Topology/PiecewiseLinear/CombinatorialSolidTorus.lean, DifferentialGeometry/Topology/PiecewiseLinear/MoiseChain.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.OpenStar
import Submission.DG.Topology.PiecewiseLinear.Cone
import Submission.DG.Topology.PiecewiseLinear.Mesh
import Submission.DG.Topology.PiecewiseLinear.Combinatorial
import Submission.DG.External.CanonicalTopology.Topology.LoopSpace.Basic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Submission.DG.Topology.PiecewiseLinear.SolidTorus
import Submission.DG.Topology.PiecewiseLinear.ManifoldWithBoundary
import Submission.DG.Topology.PiecewiseLinear.LoopTheorem.LemmaThree
import Submission.DG.Topology.PiecewiseLinear.ComponentComplex
import Submission.DG.Topology.Connected.Separation
import Submission.DG.Topology.Connected.TwoSided
import Submission.DG.Topology.PiecewiseLinear.CylindricalDiagram
import Submission.DG.Topology.PiecewiseLinear.Transition361
import Submission.DG.Topology.PiecewiseLinear.MapApproximation
import Submission.DG.Topology.PiecewiseLinear.ManifoldApproximation
import Submission.DG.Topology.PiecewiseLinear.PolyhedralGraph

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SimplicialApproximation.lean ======
section


open Set Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem mem_carrierFace_of_mem_openStar {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Geometry.SimplicialComplex ℝ F) {w y : F} (hy : y ∈ openStar L w) :
    w ∈ carrierFace L y := by
  by_contra hw
  exact hy.2 (mem_biUnion (s := {t ∈ L.faces | w ∉ t})
    (t := fun t => convexHull ℝ (t : Set F)) ⟨carrierFace_mem hy.1, hw⟩
    (mem_convexHull_carrierFace hy.1))

open Classical in
theorem exists_isSubdivision_simplicialApproximation
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (L : Geometry.SimplicialComplex ℝ F) [Finite L.faces]
    {f : E → F} (hf : ContinuousOn f K.space) (hmap : MapsTo f K.space L.space) :
    ∃ (K' : Geometry.SimplicialComplex ℝ E) (φ : E → F),
      IsSubdivision K' K ∧ K'.faces.Finite ∧
      (∀ s ∈ K'.faces, s.image φ ∈ L.faces) ∧
      ∀ x ∈ K.space, simplicialMap K' φ x ∈
        convexHull ℝ ((carrierFace L (f x) : Finset F) : Set F) := by
  classical
  have hKc : IsCompact K.space := (isPolyhedron_space K).isCompact
  choose V hVopen hVeq using fun w : {w : F // {w} ∈ L.faces} =>
    continuousOn_iff'.mp hf (avoidingUnion L w.1)ᶜ (isClosed_avoidingUnion L w.1).isOpen_compl
  obtain ⟨d, hd, hdsub⟩ := lebesgue_number_lemma_of_metric hKc hVopen (by
    intro x hx
    obtain ⟨w, hw, hxw⟩ := exists_vertex_mem_openStar L (hmap hx)
    refine mem_iUnion.mpr ⟨⟨w, hw⟩, ?_⟩
    have hx' : x ∈ f ⁻¹' (avoidingUnion L w)ᶜ ∩ K.space := ⟨hxw.2, hx⟩
    rw [hVeq ⟨w, hw⟩] at hx'
    exact hx'.1)
  obtain ⟨K', hK', hK'fin, -, hK'diam⟩ :=
    exists_isSubdivision_diam_lt K (N := Module.finrank ℝ E)
      (fun s hs => card_le_finrank_succ_of_mem_faces K hs) hd
  let _ : Finite K'.faces := hK'fin.to_subtype
  have hK'space : K'.space = K.space := hK'.space_eq
  have hstarball : ∀ v : E, closedStar K' v ⊆ ball v d := by
    intro v y hy
    obtain ⟨s, ⟨hs, hvs⟩, hys⟩ := mem_iUnion₂.mp hy
    have hbdd : Bornology.IsBounded (convexHull ℝ (s : Set E)) :=
      isBounded_convexHull.mpr s.finite_toSet.isBounded
    rw [mem_ball]
    exact lt_of_le_of_lt (dist_le_diam_of_mem hbdd hys hvs) (hK'diam s hs)
  have hvert : ∀ v : {v : E // {v} ∈ K'.faces}, ∃ w : F, {w} ∈ L.faces ∧
      ∀ y ∈ closedStar K' v.1 ∩ K.space, f y ∈ openStar L w := by
    rintro ⟨v, hv⟩
    have hvK : v ∈ K.space := by
      rw [← hK'space]
      exact K'.convexHull_subset_space hv (subset_convexHull ℝ _ (by simp))
    obtain ⟨w, hw⟩ := hdsub v hvK
    refine ⟨w.1, w.2, fun y hy => ?_⟩
    have hy' : y ∈ f ⁻¹' (avoidingUnion L w.1)ᶜ ∩ K.space := by
      rw [hVeq w]
      exact ⟨hw (hstarball v hy.1), hy.2⟩
    exact ⟨hmap hy.2, hy'.1⟩
  choose ψ hψmem hψstar using hvert
  set φ : E → F := fun x => if h : {x} ∈ K'.faces then ψ ⟨x, h⟩ else 0 with hφdef
  have hkey : ∀ s ∈ K'.faces, ∀ x ∈ convexHull ℝ (s : Set E), ∀ v ∈ s,
      φ v ∈ carrierFace L (f x) := by
    intro s hs x hxs v hv
    have hv' : {v} ∈ K'.faces :=
      K'.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    have hxK : x ∈ K.space := by
      rw [← hK'space]
      exact K'.convexHull_subset_space hs hxs
    have hxstar : x ∈ closedStar K' v :=
      mem_biUnion (s := {s ∈ K'.faces | v ∈ convexHull ℝ (s : Set E)})
        (t := fun s => convexHull ℝ (s : Set E)) ⟨hs, subset_convexHull ℝ _ hv⟩ hxs
    have hφv : φ v = ψ ⟨v, hv'⟩ := by
      rw [hφdef]
      simp only [hv', dite_eq_left]
    rw [hφv]
    exact mem_carrierFace_of_mem_openStar L (hψstar ⟨v, hv'⟩ x ⟨hxstar, hxK⟩)
  refine ⟨K', φ, hK', hK'fin, ?_, ?_⟩
  · intro s hs
    obtain ⟨p, hp⟩ := K'.nonempty_of_mem_faces hs
    have hpH : p ∈ convexHull ℝ (s : Set E) := subset_convexHull ℝ _ hp
    have hpK : p ∈ K.space := by
      rw [← hK'space]
      exact K'.convexHull_subset_space hs hpH
    refine L.down_closed (carrierFace_mem (hmap hpK)) ?_ ((K'.nonempty_of_mem_faces hs).image φ)
    exact Finset.image_subset_iff.mpr fun v hv => hkey s hs p hpH v hv
  · intro x hx
    have hxK' : x ∈ K'.space := by rw [hK'space]; exact hx
    refine convexHull_mono ?_
      (simplicialMap_mem_convexHull_image K' φ (carrierFace_mem hxK')
        (mem_convexHull_carrierFace hxK'))
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact hkey _ (carrierFace_mem hxK') x (mem_convexHull_carrierFace hxK') v hv

theorem mapsTo_lineMap_of_mem_convexHull_carrierFace
    {E F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Geometry.SimplicialComplex ℝ F) {f g : E → F} {s : Set E}
    (hmap : MapsTo f s L.space)
    (hg : ∀ x ∈ s, g x ∈ convexHull ℝ ((carrierFace L (f x) : Finset F) : Set F))
    {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    MapsTo (fun x => (1 - t) • f x + t • g x) s L.space := by
  intro x hx
  refine L.convexHull_subset_space (carrierFace_mem (hmap hx)) ?_
  exact (convex_convexHull ℝ _) (mem_convexHull_carrierFace (hmap hx)) (hg x hx)
    (by linarith) ht₀ (by ring)

open Classical in
theorem exists_isPiecewiseAffineOn_mapsTo_dist_lt
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (L : Geometry.SimplicialComplex ℝ F) [Finite L.faces]
    {f : E → F} (hf : ContinuousOn f K.space) (hmap : MapsTo f K.space L.space)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → F, IsPiecewiseAffineOn g K.space ∧ MapsTo g K.space L.space ∧
      (∀ x ∈ K.space, dist (g x) (f x) < ε) ∧
      ContinuousOn (fun p : ℝ × E => (1 - p.1) • f p.2 + p.1 • g p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ K.space) ∧
      MapsTo (fun p : ℝ × E => (1 - p.1) • f p.2 + p.1 • g p.2)
        (Set.Icc (0 : ℝ) 1 ×ˢ K.space) L.space := by
  classical
  obtain ⟨L', hL', hL'fin, -, hL'diam⟩ :=
    exists_isSubdivision_diam_lt L (N := Module.finrank ℝ F)
      (fun s hs => card_le_finrank_succ_of_mem_faces L hs) hε
  let _ : Finite L'.faces := hL'fin.to_subtype
  have hL'space : L'.space = L.space := hL'.space_eq
  obtain ⟨K', φ, hK', hK'fin, hφ, hclose⟩ :=
    exists_isSubdivision_simplicialApproximation K L' hf (by rw [hL'space]; exact hmap)
  let _ : Finite K'.faces := hK'fin.to_subtype
  have hK'space : K'.space = K.space := hK'.space_eq
  have hgc : ContinuousOn (simplicialMap K' φ) K.space := by
    rw [← hK'space]
    exact (isPiecewiseAffineOn_simplicialMap K' φ).continuousOn
  have hmapL' : MapsTo f K.space L'.space := by rw [hL'space]; exact hmap
  refine ⟨simplicialMap K' φ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hK'space]
    exact isPiecewiseAffineOn_simplicialMap K' φ
  · rw [← hL'space, ← hK'space]
    exact simplicialMap_mapsTo K' L' φ hφ
  · intro x hx
    have hxL : f x ∈ L'.space := by rw [hL'space]; exact hmap hx
    have hbdd : Bornology.IsBounded (convexHull ℝ ((carrierFace L' (f x) : Finset F) : Set F)) :=
      isBounded_convexHull.mpr (carrierFace L' (f x)).finite_toSet.isBounded
    exact lt_of_le_of_lt
      (dist_le_diam_of_mem hbdd (hclose x hx) (mem_convexHull_carrierFace hxL))
      (hL'diam _ (carrierFace_mem hxL))
  · exact ((continuousOn_const.sub (continuous_fst.continuousOn)).smul
      (hf.comp (s := Set.Icc (0 : ℝ) 1 ×ˢ K.space) continuous_snd.continuousOn fun p hp => hp.2)).add
      ((continuous_fst.continuousOn).smul (hgc.comp continuous_snd.continuousOn fun p hp => hp.2))
  · intro p hp
    rw [← hL'space]
    exact mapsTo_lineMap_of_mem_convexHull_carrierFace L' hmapL' hclose hp.1.1 hp.1.2 hp.2

theorem eqOn_simplicialApproximation_of_mem_carrierFace_singleton
    {E F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Geometry.SimplicialComplex ℝ F) {f g : E → F} {s : Set E}
    (hmap : MapsTo f s L.space)
    (hg : ∀ x ∈ s, g x ∈ convexHull ℝ ((carrierFace L (f x) : Finset F) : Set F))
    {x : E} (hx : x ∈ s) (hcard : (carrierFace L (f x)).card = 1) : g x = f x := by
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
  have hsub : convexHull ℝ ((carrierFace L (f x) : Finset F) : Set F) = {v} := by
    rw [hv]
    simp
  have h1 := hg x hx
  have h2 := mem_convexHull_carrierFace (hmap hx)
  rw [hsub] at h1 h2
  rw [h1, h2]

theorem homotopic_restrict_of_continuousOn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X} {T : Set Y}
    {f g : X → Y} (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hfT : MapsTo f S T) (hgT : MapsTo g S T)
    {H : ℝ × X → Y} (hH : ContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ S))
    (hHT : MapsTo H (Set.Icc (0 : ℝ) 1 ×ˢ S) T)
    (h0 : ∀ x ∈ S, H (0, x) = f x) (h1 : ∀ x ∈ S, H (1, x) = g x) :
    ContinuousMap.Homotopic
      (⟨fun x : S => (⟨f x, hfT x.2⟩ : T), hf.domRestrict.subtype_mk _⟩ : C(S, T))
      (⟨fun x : S => (⟨g x, hgT x.2⟩ : T), hg.domRestrict.subtype_mk _⟩ : C(S, T)) := by
  refine ⟨{ toFun := fun q => ⟨H ((q.1 : ℝ), (q.2 : X)), hHT ⟨q.1.2, q.2.2⟩⟩
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · refine Continuous.subtype_mk ?_ _
    refine hH.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)) ?_
    exact fun q => ⟨q.1.2, q.2.2⟩
  · intro x
    exact Subtype.ext (h0 x x.2)
  · intro x
    exact Subtype.ext (h1 x x.2)

open Classical in
theorem exists_isPiecewiseAffineOn_mapsTo_dist_lt_homotopic
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (L : Geometry.SimplicialComplex ℝ F) [Finite L.faces]
    {f : E → F} (hf : ContinuousOn f K.space) (hmap : MapsTo f K.space L.space)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : E → F) (hg : IsPiecewiseAffineOn g K.space) (hgmap : MapsTo g K.space L.space),
      (∀ x ∈ K.space, dist (g x) (f x) < ε) ∧
      ContinuousMap.Homotopic
        (⟨fun x : K.space => (⟨f x, hmap x.2⟩ : L.space), hf.domRestrict.subtype_mk _⟩ :
          C(K.space, L.space))
        (⟨fun x : K.space => (⟨g x, hgmap x.2⟩ : L.space),
          hg.continuousOn.domRestrict.subtype_mk _⟩ : C(K.space, L.space)) := by
  obtain ⟨g, hg, hgmap, hdist, hHcont, hHmap⟩ :=
    exists_isPiecewiseAffineOn_mapsTo_dist_lt K L hf hmap hε
  refine ⟨g, hg, hgmap, hdist, ?_⟩
  exact homotopic_restrict_of_continuousOn hf hg.continuousOn hmap hgmap hHcont hHmap
    (fun x _ => by simp) (fun x _ => by simp)

open Classical in
theorem exists_isPiecewiseAffineOn_freeLoop_homotopic
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (J : Geometry.SimplicialComplex ℝ E) [Finite J.faces]
    (L : Geometry.SimplicialComplex ℝ F) [Finite L.faces]
    (e : loopCircle ≃ₜ J.space) (γ : freeLoop L.space) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : E → F) (hg : IsPiecewiseAffineOn g J.space) (hgmap : MapsTo g J.space L.space),
      γ.Homotopic
        ((⟨fun x : J.space => (⟨g x, hgmap x.2⟩ : L.space),
          hg.continuousOn.domRestrict.subtype_mk _⟩ : C(J.space, L.space)).comp
            (e : C(loopCircle, J.space))) := by
  classical
  set Φ : C(J.space, L.space) := γ.comp (e.symm : C(J.space, loopCircle)) with hΦdef
  set f : E → F := fun x => if h : x ∈ J.space then ((Φ ⟨x, h⟩ : L.space) : F) else 0 with hfdef
  have hfval : ∀ x : J.space, f x = ((Φ x : L.space) : F) := by
    intro x
    rw [hfdef]
    simp only [dite_eq_left x.2]
  have hf : ContinuousOn f J.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : J.space.domRestrict f = fun x => ((Φ x : L.space) : F) := funext hfval
    rw [hres]
    exact continuous_subtype_val.comp Φ.continuous
  have hmap : MapsTo f J.space L.space := by
    intro x hx
    rw [hfval ⟨x, hx⟩]
    exact (Φ ⟨x, hx⟩).2
  obtain ⟨g, hg, hgmap, -, hhom⟩ :=
    exists_isPiecewiseAffineOn_mapsTo_dist_lt_homotopic J L hf hmap hε
  refine ⟨g, hg, hgmap, ?_⟩
  have hFΦ : (⟨fun x : J.space => (⟨f x, hmap x.2⟩ : L.space),
      hf.domRestrict.subtype_mk _⟩ : C(J.space, L.space)) = Φ :=
    ContinuousMap.ext fun x => Subtype.ext (hfval x)
  rw [hFΦ] at hhom
  have hγ : γ = Φ.comp (e : C(loopCircle, J.space)) :=
    ContinuousMap.ext fun t => by rw [hΦdef]; simp
  rw [hγ]
  exact hhom.comp (ContinuousMap.Homotopic.refl (e : C(loopCircle, J.space)))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SimplicialApproximation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CombinatorialSolidTorus.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
def IsCombinatorialSolidTorus (S : Set E) : Prop :=
  IsTopologicalSolidTorus S ∧
    ∃ n : ℕ, 3 ≤ n ∧ ∃ C : Fin n → Geometry.SimplicialComplex ℝ E,
      (∀ i, (C i).faces.Finite) ∧ (⋃ i, (C i).space) = S ∧
      (∀ i, IsPLBall 3 (C i).space) ∧
      ∀ i j, i ≠ j →
        (((C i).space ∩ (C j).space).Nonempty ↔ (SimpleGraph.cycleGraph n).Adj i j) ∧
        ((SimpleGraph.cycleGraph n).Adj i j →
          IsPLBall 2 ((C i).space ∩ (C j).space) ∧
          (C i).space ∩ (C j).space ⊆ (boundaryComplex 3 (C i)).space ∧
          (C i).space ∩ (C j).space ⊆ (boundaryComplex 3 (C j)).space)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CombinatorialSolidTorus.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/MoiseChain.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

def IsNullHomotopic {X : Type u} [TopologicalSpace X] (γ : freeLoop X) : Prop :=
  ∃ x : X, γ.Homotopic (ContinuousMap.const _ x)

def Moise251 : Prop :=
  ∀ {N : ℕ} (S : NormalSystem (EuclideanSpace ℝ (Fin N))),
    Nonempty (NormalSystem.NonsingularCell S)

open Classical in
def Moise252 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (_ : Finite K.faces),
    IsCombinatorialManifoldWithBoundary 3 K → IsOrientable 3 K →
    ∀ c : ConnectedComponents (boundaryComplex 3 K).space,
    ∀ hsub : (connectedComponentComplex (boundaryComplex 3 K) c).space ⊆ K.space,
    ∀ γ : freeLoop (connectedComponentComplex (boundaryComplex 3 K) c).space,
      IsNullHomotopic ((⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
        C((connectedComponentComplex (boundaryComplex 3 K) c).space, K.space)).comp γ) →
      ¬ IsNullHomotopic γ →
      ∃ (Δ : Set E) (r : (Fin 3 → ℝ) → E),
        IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧
        Δ ⊆ K.space ∧
        Δ ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2 ∧
        ∃ hboundary : r '' stdSimplexBoundary 2 ⊆
            (connectedComponentComplex (boundaryComplex 3 K) c).space,
          ¬ (⟨Set.inclusion hboundary, continuous_inclusion hboundary⟩ :
            C(r '' stdSimplexBoundary 2,
              (connectedComponentComplex (boundaryComplex 3 K) c).space)).Nullhomotopic

open Classical in
def Moise264 : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (_ : Finite K.faces),
    IsCombinatorialManifoldWithBoundary 3 K →
    ∀ (L : Geometry.SimplicialComplex ℝ E) (_ : Finite L.faces),
      IsCombinatorialManifold 2 L →
      L.space ⊆ K.space \ (boundaryComplex 3 K).space → IsTwoSided L.space →
    let S := L.space
    ∀ (x : S) (g : FundamentalGroup S x),
      g ≠ 1 →
      (∀ hsub : S ⊆ K.space,
        FundamentalGroup.map (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
          C(S, K.space)) x g = 1) →
      ∃ (Δ : Set E) (r : (Fin 3 → ℝ) → E),
        IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧
        Δ ⊆ K.space \ (boundaryComplex 3 K).space ∧
        Δ ∩ S = r '' stdSimplexBoundary 2 ∧
        ∃ hboundary : r '' stdSimplexBoundary 2 ⊆ S,
          ¬ (⟨Set.inclusion hboundary, continuous_inclusion hboundary⟩ :
            C(r '' stdSimplexBoundary 2, S)).Nullhomotopic

def IsTopologicalCell (n : ℕ) {E : Type u} [TopologicalSpace E] (C : Set E) : Prop :=
  Nonempty (C ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)

def IsSphericalShell {E : Type u} [TopologicalSpace E] (X B₀ B₁ : Set E) : Prop :=
  ∃ φ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Set.Icc (0 : ℝ) 1) ≃ₜ X,
    B₀ = Subtype.val '' (φ '' {p | (p.2 : ℝ) = 0}) ∧
    B₁ = Subtype.val '' (φ '' {p | (p.2 : ℝ) = 1})

def Moise304 : Prop :=
  ∀ (X B₀ B₁ : Set (EuclideanSpace ℝ (Fin 3))),
    IsSphericalShell X B₀ B₁ →
    ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
      IsPLSphere 2 B ∧ B ⊆ interior X ∧ Separates B B₀ B₁

def Moise305 : Prop :=
  ∀ (C₁ C₂ : Set (EuclideanSpace ℝ (Fin 3))),
    IsTopologicalCell 3 C₁ → IsTopologicalCell 3 C₂ → C₁ ⊆ interior C₂ →
    IsSphericalShell (closure (C₂ \ C₁)) (frontier C₁) (frontier C₂) →
    ∃ C : Set (EuclideanSpace ℝ (Fin 3)),
      IsPLBall 3 C ∧ C₁ ⊆ interior C ∧ C ⊆ interior C₂

def Moise341 : Prop :=
  ∀ (C : Set (EuclideanSpace ℝ (Fin 3))), IsPLBall 3 C →
    ∀ h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContinuousOn h C → InjOn h C →
    ∀ ε : ℝ, 0 < ε →
      ∃ f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        IsPLHomeomorphOn f C (f '' C) ∧ ∀ x ∈ C, dist (f x) (h x) < ε

def IsPLTorus (T : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  IsPolyhedron T ∧
    Nonempty (T ≃ₜ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))

def IsToroidalShell {E : Type u} [TopologicalSpace E] (Y T₀ T₁ : Set E) : Prop :=
  ∃ φ : ((Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) × Set.Icc (0 : ℝ) 1) ≃ₜ Y,
    T₀ = Subtype.val '' (φ '' {p | (p.2 : ℝ) = 0}) ∧
    T₁ = Subtype.val '' (φ '' {p | (p.2 : ℝ) = 1})

def Moise306 : Prop :=
  ∀ (Y T₀ T₁ : Set (EuclideanSpace ℝ (Fin 3))),
    IsToroidalShell Y T₀ T₁ →
    ∃ T : Set (EuclideanSpace ℝ (Fin 3)),
      IsPLTorus T ∧ T ⊆ interior Y ∧ Separates T T₀ T₁

def HasCylindricalDiagram (S : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ f : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3),
    IsCylindricalDiagram f (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) S

def Moise307 : Prop :=
  ∀ (S₁ S₂ : Set (EuclideanSpace ℝ (Fin 3))),
    IsTopologicalSolidTorus S₁ → IsTopologicalSolidTorus S₂ → S₁ ⊆ interior S₂ →
    IsToroidalShell (closure (S₂ \ S₁)) (frontier S₁) (frontier S₂) →
    ∃ S : Set (EuclideanSpace ℝ (Fin 3)),
      HasCylindricalDiagram S ∧ S₁ ⊆ interior S ∧ S ⊆ interior S₂

open Classical in
def Moise331 : Prop :=
  ∀ (L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) (_ : Finite L.faces),
    (∀ s ∈ L.faces, s.card ≤ 2) →
    (∃ e ∈ L.faces, e.card = 2) →
    IsConnected L.space →
    (∀ v : L.vertices,
      ((SimplicialComplex.edgeGraph L).neighborSet v).ncard ≠ 1) →
    ∀ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U → L.space ⊆ U →
    ∀ h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      Topology.IsEmbedding (U.domRestrict h) →
    ∀ ε : ℝ, 0 < ε →
      ∃ (T L' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))),
        T.faces.Finite ∧
        IsSubdivision L' L ∧
        L'.faces ⊆ T.faces ∧
        IsCombinatorialManifoldWithBoundary 3 T ∧
        T.space ∈ nhdsSet L.space ∧
        IsCombinatorialManifoldWithBoundary 3 (derivedNeighborhood T L') ∧
        (derivedNeighborhood T L').space ∈ nhdsSet L.space ∧
        (derivedNeighborhood T L').space ⊆ U ∧
        ∃ f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
          IsPLHomeomorphOn f (derivedNeighborhood T L').space
            (f '' (derivedNeighborhood T L').space) ∧
          f '' (derivedNeighborhood T L').space ∈ nhdsSet (h '' L.space) ∧
          ∀ x ∈ (derivedNeighborhood T L').space, dist (f x) (h x) < ε

open Classical in
theorem Moise331.applies_to_tetrahedron_oneSkeleton (h331 : Moise331) :
    ∃ L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)),
      L.faces.Finite ∧
      (∃ v : L.vertices,
        ((SimplicialComplex.edgeGraph L).neighborSet v).ncard = 3) ∧
      ∀ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U → L.space ⊆ U →
      ∀ h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        Topology.IsEmbedding (U.domRestrict h) →
      ∀ ε : ℝ, 0 < ε →
        ∃ (T L' : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))),
          T.faces.Finite ∧
          IsSubdivision L' L ∧
          L'.faces ⊆ T.faces ∧
          IsCombinatorialManifoldWithBoundary 3 T ∧
          T.space ∈ nhdsSet L.space ∧
          IsCombinatorialManifoldWithBoundary 3 (derivedNeighborhood T L') ∧
          (derivedNeighborhood T L').space ∈ nhdsSet L.space ∧
          (derivedNeighborhood T L').space ⊆ U ∧
          ∃ f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
            IsPLHomeomorphOn f (derivedNeighborhood T L').space
              (f '' (derivedNeighborhood T L').space) ∧
            f '' (derivedNeighborhood T L').space ∈ nhdsSet (h '' L.space) ∧
            ∀ x ∈ (derivedNeighborhood T L').space, dist (f x) (h x) < ε := by
  obtain ⟨L, hfin, hdim, hedge, hconn, hend, hbranch⟩ := exists_tetrahedron_oneSkeleton
  let _ : Finite L.faces := hfin.to_subtype
  exact ⟨L, hfin, hbranch, h331 L inferInstance hdim hedge hconn hend⟩

open Classical in
def Moise351 : Prop :=
  ∀ {M₁ M₂ : Type u} [TopologicalSpace M₁] [T2Space M₁] [SecondCountableTopology M₁]
    [MetricSpace M₂] [SecondCountableTopology M₂]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
    [HasGroupoid M₁ (plGroupoid 3)] [HasGroupoid M₂ (plGroupoid 3)]
    {U : Set M₁} (_ : IsOpen U) {K : Set M₁} (_ : K ⊆ U) (_ : IsClosed (((↑) : U → M₁) ⁻¹' K))
    (_ : IsLocallyFinitePolyhedralGraph (n := 3) K)
    {h : M₁ → M₂} (_ : Topology.IsEmbedding (U.domRestrict h))
    (φ : M₁ → ℝ) (_ : ContinuousOn φ U) (_ : ∀ x ∈ U, 0 < φ x),
    ∃ N : Set M₁,
      IsLocallyFiniteRegularNeighborhoodOf (n := 3) N K U ∧
      ∃ f : M₁ → M₂, IsPLHomeomorphInto 3 f N ∧
        f '' N ∈ nhdsSet (h '' K) ∧ ∀ x ∈ N, dist (f x) (h x) < φ x

def PLMapApproximation : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E}, IsPolyhedron P → IsCompact P →
    ∀ {f : E → EuclideanSpace ℝ (Fin 3)}, ContinuousOn f P →
    ∀ ε : ℝ, 0 < ε →
      ∃ g : E → EuclideanSpace ℝ (Fin 3),
        IsPiecewiseAffineOn g P ∧ ∀ x ∈ P, dist (g x) (f x) < ε

theorem plMapApproximation : PLMapApproximation := by
  intro E _ _ _ P hP hPc f hf ε hε
  exact exists_isPiecewiseAffineOn_dist_lt hP hPc hf hε

def PLPolyhedronMapApproximation : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (L : Geometry.SimplicialComplex ℝ F) [Finite L.faces]
    {f : E → F}, ContinuousOn f K.space → MapsTo f K.space L.space →
    ∀ ε : ℝ, 0 < ε →
      ∃ g : E → F, IsPiecewiseAffineOn g K.space ∧ MapsTo g K.space L.space ∧
        ∀ x ∈ K.space, dist (g x) (f x) < ε

theorem plPolyhedronMapApproximation : PLPolyhedronMapApproximation := by
  intro E F _ _ _ _ _ _ K _ L _ f hf hmap ε hε
  obtain ⟨g, hg, hgmap, hdist, -, -⟩ :=
    exists_isPiecewiseAffineOn_mapsTo_dist_lt K L hf hmap hε
  exact ⟨g, hg, hgmap, hdist⟩

def PLManifoldMapApproximation : Prop :=
  ∀ {n : ℕ} {M : Type} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [HasGroupoid M (plGroupoid 3)]
    {P Q : Set (EuclideanSpace ℝ (Fin n))}, IsPolyhedron P → IsPolyhedron Q → Q ⊆ P →
    ∀ {f : EuclideanSpace ℝ (Fin n) → M}, ContinuousOn f P → IsPLOn n 3 f Q →
    ∀ ε : ℝ, 0 < ε →
      ∃ g : EuclideanSpace ℝ (Fin n) → M,
        IsPLOn n 3 g P ∧ EqOn g f Q ∧ ∀ x ∈ P, dist (g x) (f x) < ε

theorem plManifoldMapApproximation : PLManifoldMapApproximation := by
  intro n M _ _ _ P Q hP hQ hQP f hf hfQ ε hε
  exact exists_isPLOn_dist_lt_eqOn hP hQ hQP hf hfQ hε

def TopologicalCellComplementConnected : Prop :=
  ∀ C : Set (EuclideanSpace ℝ (Fin 3)), IsTopologicalCell 3 C → IsConnected Cᶜ

def IsSpine (S J : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∃ (φ : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ S)
    (p : EuclideanSpace ℝ (Fin 2)),
    p ∈ interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
    J = Subtype.val '' (φ '' {q | (q.1 : EuclideanSpace ℝ (Fin 2)) = p})

def Moise308 : Prop :=
  ∀ (S J : Set (EuclideanSpace ℝ (Fin 3))),
    HasCylindricalDiagram S → IsSpine S J →
    ∀ hJS : J ⊆ S, ∀ x : J,
      Subgroup.closure (Set.range (FundamentalGroup.map
        (⟨Set.inclusion hJS, continuous_inclusion hJS⟩ : C(J, S)) x)) = ⊤

section AnnularSeparation

open _root_.Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

def IsPLAnnulusWithEnds (X J₀ J₁ : Set E3) : Prop :=
  ∃ (J : Set E3) (ρ : E3 × ℝ → E3), IsPLSphere 1 J ∧
    IsPLHomeomorphOn ρ (J ×ˢ Icc (0 : ℝ) 1) X ∧
    J₀ = ρ '' (J ×ˢ {(0 : ℝ)}) ∧ J₁ = ρ '' (J ×ˢ {(1 : ℝ)})

def Moise303 : Prop :=
  ∀ (M H K C Δ D₁ D₂ Ω : Set E3) (r r₁ r₂ : (Fin 3 → ℝ) → E3),
    IsOpen M → IsConnected M → H ⊆ M → K ⊆ M → Disjoint H K →
    IsClosed (((↑) : M → E3) ⁻¹' H) → IsClosed (((↑) : M → E3) ⁻¹' K) →
    C ⊆ M → IsClosed (((↑) : M → E3) ⁻¹' C) →
    Separates (((↑) : M → E3) ⁻¹' C) (((↑) : M → E3) ⁻¹' H) (((↑) : M → E3) ⁻¹' K) →
    IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ → Δ ⊆ C →
    IsPLHomeomorphOn r₁ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₁ →
    IsPLHomeomorphOn r₂ (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D₂ →
    D₁ ∩ D₂ = Δ → D₁ ∪ D₂ ⊆ C → D₁ ∪ D₂ ∈ 𝓝ˢ[C] Δ →
    Δ ⊆ D₁ \ r₁ '' stdSimplexBoundary 2 → Δ ⊆ D₂ \ r₂ '' stdSimplexBoundary 2 →
    IsOpen Ω → Δ ⊆ Ω → Ω ⊆ M → Disjoint Ω (H ∪ K) →
    ∃ (C' A₁ Δ₁ J₁ : Set E3) (r' : (Fin 3 → ℝ) → E3),
      IsClosed (((↑) : M → E3) ⁻¹' C') ∧ C' ⊆ M ∧
      Separates (((↑) : M → E3) ⁻¹' C') (((↑) : M → E3) ⁻¹' H) (((↑) : M → E3) ⁻¹' K) ∧
      C' \ Ω = C \ Ω ∧ D₂ ⊆ C' ∧
      IsPLAnnulusWithEnds A₁ (r '' stdSimplexBoundary 2) J₁ ∧ A₁ ⊆ D₁ ∩ Ω ∧
      A₁ ∩ Δ = r '' stdSimplexBoundary 2 ∧
      IsPLHomeomorphOn r' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ₁ ∧ J₁ = r' '' stdSimplexBoundary 2 ∧
      Δ₁ ⊆ Ω ∧ Δ₁ ∩ C = J₁ ∧
      C' = (C \ (A₁ \ (r '' stdSimplexBoundary 2 ∪ J₁))) ∪ Δ₁

open Classical in
def Moise286 : Prop :=
  ∀ (S : Set E3), IsCombinatorialSolidTorus S → ∀ (n : ℕ) (G : Fin n → Set E3), 1 < n →
    (∀ i, IsPLSphere 1 (G i)) → (∀ i, G i ⊆ frontier S) →
    Pairwise (fun i j => Disjoint (G i) (G j)) →
    (∀ i, ¬ ∃ (Δ : Set E3) (r : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Δ ∧ Δ ⊆ frontier S ∧
        G i = r '' stdSimplexBoundary 2) →
    ∀ x ∈ frontier S \ (⋃ i, G i), ∃ i j : Fin n, i ≠ j ∧
      IsPLAnnulusWithEnds (closure (connectedComponentIn (frontier S \ ⋃ i, G i) x)) (G i) (G j)

open Classical in
def Moise267 : Prop :=
  ∀ M : Fin 3 → Geometry.SimplicialComplex ℝ E3, (∀ i, (M i).faces.Finite) →
    (∀ i, IsCombinatorialManifoldWithBoundary 2 (M i)) → (∀ i, IsConnected (M i).space) →
    (∀ i j, (boundaryComplex 2 (M i)).space = (boundaryComplex 2 (M j)).space) →
    (boundaryComplex 2 (M 0)).space.Nonempty →
    (∀ i j, i ≠ j → Disjoint ((M i).space \ (boundaryComplex 2 (M i)).space)
      ((M j).space \ (boundaryComplex 2 (M j)).space)) →
    ∀ x ∉ (⋃ i, (M i).space),
      ¬ Bornology.IsBounded (connectedComponentIn (⋃ i, (M i).space)ᶜ x) →
      ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        frontier (connectedComponentIn (⋃ i, (M i).space)ᶜ x) = (M i).space ∪ (M j).space ∧
        ∀ y ∈ (M k).space \ (boundaryComplex 2 (M k)).space,
          Bornology.IsBounded (connectedComponentIn ((M i).space ∪ (M j).space)ᶜ y)

end AnnularSeparation

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/MoiseChain.lean ======
