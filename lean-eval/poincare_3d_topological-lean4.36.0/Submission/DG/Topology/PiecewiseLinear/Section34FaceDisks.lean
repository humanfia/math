-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/BallWindingObstruction.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34TraceArcs.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34FaceDisks.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.UrysohnsLemma
import Submission.DG.Topology.PiecewiseLinear.CoveringLift
import Submission.DG.Topology.PiecewiseLinear.CircleClosedCover
import Submission.DG.Topology.PiecewiseLinear.Section34TargetCells
import Submission.DG.Topology.PiecewiseLinear.PLCellOnBoundary
import Submission.DG.Topology.PiecewiseLinear.SphereInnermostDisk

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BallWindingObstruction.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPreconnected.eq_of_forall_eq_intCast {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {f : X → ℝ} (hf : ContinuousOn f S)
    (hint : ∀ x ∈ S, ∃ n : ℤ, f x = n) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
  have hI := hS.image f hf
  have key : ∀ a ∈ S, ∀ b ∈ S, ¬ f a < f b := by
    intro a ha b hb hab
    obtain ⟨m, hm⟩ := hint a ha
    obtain ⟨k, hk⟩ := hint b hb
    have hmk : m < k := by
      rw [hm, hk] at hab
      exact_mod_cast hab
    have hmk' : (m : ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr hmk
    obtain ⟨z, hz, hfz⟩ := hI.Icc_subset (mem_image_of_mem f ha) (mem_image_of_mem f hb)
      (show f a + 1 / 2 ∈ Icc (f a) (f b) from ⟨by linarith, by rw [hm, hk]; linarith⟩)
    obtain ⟨l, hl⟩ := hint z hz
    have h2 : ((2 * (l - m) : ℤ) : ℝ) = 1 := by
      push_cast
      linarith
    have h3 : 2 * (l - m) = 1 := by exact_mod_cast h2
    omega
  rcases lt_trichotomy (f x) (f y) with h | h | h
  · exact absurd h (key x hx y hy)
  · exact h
  · exact absurd h (key y hy x hx)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLBall.not_subset_union_of_joined_twice {n : ℕ} {D V T E₀ E₁ A B : Set E}
    (hD : IsPLBall n D) (hV : IsClosed V) (hT : IsClosed T) (hE₀ : IsClosed E₀)
    (hE₁ : IsClosed E₁) (hE : Disjoint E₀ E₁) (hVT : V ∩ T ⊆ E₀ ∪ E₁)
    (hA : IsPreconnected A) (hAV : A ⊆ V) (hAD : A ⊆ D)
    (hB : IsPreconnected B) (hBT : B ⊆ T) (hBD : B ⊆ D) {p₀ p₁ : E}
    (hp₀ : p₀ ∈ A ∩ B ∩ E₀) (hp₁ : p₁ ∈ A ∩ B ∩ E₁) : ¬ D ⊆ V ∪ T := by
  classical
  intro hDVT
  obtain ⟨φ, hφ₀, hφ₁, -⟩ := exists_continuous_zero_one_of_isClosed hE₀ hE₁ hE
  have hcov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let g : E → AddCircle (1 : ℝ) := fun x => if x ∈ V then (φ x : AddCircle (1 : ℝ)) else 0
  have hgV : ∀ x ∈ V, g x = (φ x : AddCircle (1 : ℝ)) := fun x hx => ite_eq_left hx
  have hgT : ∀ x ∈ T, g x = 0 := by
    intro x hx
    by_cases hxV : x ∈ V
    · rw [hgV x hxV]
      rcases hVT ⟨hxV, hx⟩ with h | h
      · rw [hφ₀ h]
        exact AddCircle.coe_zero (1 : ℝ)
      · rw [hφ₁ h]
        exact AddCircle.coe_period (1 : ℝ)
    · exact ite_eq_right hxV
  have hgc : ContinuousOn g (V ∪ T) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hV hT
    · exact (hcov.continuous.comp φ.continuous).continuousOn.congr hgV
    · exact continuousOn_const.congr hgT
  let F : C(D, AddCircle (1 : ℝ)) :=
    ⟨fun y => g y, (hgc.mono hDVT).comp_continuous continuous_subtype_val fun y => y.2⟩
  have hp₀D : p₀ ∈ D := hAD hp₀.1.1
  obtain ⟨G, ⟨hGF, -⟩, -⟩ := hcov.exists_unique_lift_of_isPLBall hD F ⟨p₀, hp₀D⟩ 0
    ((AddCircle.coe_zero (1 : ℝ)).trans (hgT p₀ (hBT hp₀.1.2)).symm)
  let Gt : E → ℝ := fun x => if hx : x ∈ D then G ⟨x, hx⟩ else 0
  have hGt : ∀ x (hx : x ∈ D), Gt x = G ⟨x, hx⟩ := fun x hx => dite_eq_left hx
  have hGtc : ContinuousOn Gt D := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : D.domRestrict Gt = G := funext fun y => hGt y y.2
    rw [hres]
    exact G.continuous
  have hlift : ∀ x ∈ D, (Gt x : AddCircle (1 : ℝ)) = g x := by
    intro x hx
    rw [hGt x hx]
    exact congrFun hGF ⟨x, hx⟩
  have hB' : Gt p₀ = Gt p₁ := by
    refine IsPreconnected.eq_of_forall_eq_intCast hB (hGtc.mono hBD) (fun x hx => ?_)
      hp₀.1.2 hp₁.1.2
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp
      ((hlift x (hBD hx)).trans (hgT x (hBT hx)))
    exact ⟨k, by rw [← hk, zsmul_eq_mul, mul_one]⟩
  have hA' : Gt p₀ - φ p₀ = Gt p₁ - φ p₁ := by
    refine IsPreconnected.eq_of_forall_eq_intCast hA (f := fun x => Gt x - φ x)
      ((hGtc.mono hAD).sub φ.continuous.continuousOn) (fun x hx => ?_) hp₀.1.1 hp₁.1.1
    have hz : ((Gt x - φ x : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, hlift x (hAD hx), hgV x (hAV hx), sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    exact ⟨k, by rw [← hk, zsmul_eq_mul, mul_one]⟩
  have h0 : φ p₀ = 0 := hφ₀ hp₀.2
  have h1 : φ p₁ = 1 := hφ₁ hp₁.2
  rw [h0, h1] at hA'
  linarith

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BallWindingObstruction.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34TraceArcs.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ : M₁ → M₂}

theorem Section34CutFrame.isPLCellOn_inter_vertexBallImage_of_chart
    (hcut : Section34CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (section34CutNeighborhood src))
    {s : Section34SimplexIndex 𝒦 3} {c : OpenPartialHomeomorph M₂ E3}
    (hc : c ∈ (plGroupoid 3).maximalAtlas M₂)
    (hTc : section34FaceTorus (section34VertexBallImage src f₁) s ⊆ c.source)
    {J F : Set M₂} (hJ : IsPLSphere 1 (c '' J)) (hJF : J ⊆ F)
    (hF : ∀ w : Section34VertexIndex 𝒦 𝒦', ¬ Section34Incident w.1 s.1 →
      F ∩ section34VertexBallImage src f₁ w = ∅)
    (hJT : J ⊆ frontier (section34FaceTorus (section34VertexBallImage src f₁) s))
    (hJE : ∀ e : Section34EdgeIndex 𝒦 𝒦', Section34Incident e.1 s.1 →
      ∃ p, J ∩ section34SplitDiskImage srcBd f₁ e = {p})
    {w : Section34VertexIndex 𝒦 𝒦'} (hw : Section34Incident w.1 s.1) :
    IsPLCellOn 1 (J ∩ section34VertexBallImage src f₁ w)
        (J ∩ section34VertexBallImage src f₁ w ∩ ⋃ e, section34SplitDiskImage src f₁ e) ∧
      IsPreconnected (J ∩ ⋃ (u : Section34VertexIndex 𝒦 𝒦')
        (_ : Section34Incident u.1 s.1 ∧ u ≠ w), section34VertexBallImage src f₁ u) := by
  classical
  obtain ⟨-, hsub, hmap, -⟩ := id hcut
  have hinj : InjOn f₁ (section34CutNeighborhood src) := hf₁.injOn
  have hVcell := hcut.isPLCellOn_vertexBallImage hf₁
  have hVc : ∀ u : Section34VertexIndex 𝒦 𝒦', IsClosed (section34VertexBallImage src f₁ u) :=
    fun u => (hVcell u).isCompact.isClosed
  have hJTs : J ⊆ section34FaceTorus (section34VertexBallImage src f₁) s :=
    hJT.trans (isClosed_section34FaceTorus hsub hVc s).frontier_subset
  have hJc : J ⊆ c.source := hJTs.trans hTc
  have hVsrc : ∀ u : Section34VertexIndex 𝒦 𝒦', Section34Incident u.1 s.1 →
      section34VertexBallImage src f₁ u ⊆ c.source := fun u hu x hx =>
    hTc (mem_section34FaceTorus_iff.mpr ⟨u, hu, hx⟩)
  have hinc : ∀ (u : Section34VertexIndex 𝒦 𝒦') (x : M₂), x ∈ J →
      x ∈ section34VertexBallImage src f₁ u → Section34Incident u.1 s.1 := by
    intro u x hxJ hxu
    by_contra hn
    have hx : x ∈ F ∩ section34VertexBallImage src f₁ u := ⟨hJF hxJ, hxu⟩
    rw [hF u hn] at hx
    exact hx
  have hsubinc : ∀ (e : Section34EdgeIndex 𝒦 𝒦') (u : Section34VertexIndex 𝒦 𝒦'),
      Section34Incident e.1 s.1 → u.1 ⊆ e.1 → Section34Incident u.1 s.1 :=
    fun _ _ he hu => (Finset.coe_subset.mpr hu).trans he
  have hEinc : ∀ (e : Section34EdgeIndex 𝒦 𝒦') (x : M₂), x ∈ J →
      x ∈ section34SplitDiskImage src f₁ e → Section34Incident e.1 s.1 := by
    intro e x hxJ hxe
    obtain ⟨u, u', -, heu, hEeq⟩ := hcut.splitDiskImage_eq_inter hinj e
    rw [hEeq] at hxe
    change (e.1 : Set Ea) ⊆ convexHull ℝ (s.1 : Set Ea)
    rw [heu]
    exact union_subset (hinc u x hxJ hxe.1) (hinc u' x hxJ hxe.2)
  have hJEbd : ∀ (e : Section34EdgeIndex 𝒦 𝒦') (x : M₂), x ∈ J →
      x ∈ section34SplitDiskImage src f₁ e → x ∈ section34SplitDiskImage srcBd f₁ e := by
    intro e x hxJ hxe
    by_contra hxb
    have he := hEinc e x hxJ hxe
    have hint := hcut.splitDiskImage_sdiff_subset_interior hf₁ e hc
      (fun u hu => hVsrc u (hsubinc e u he hu)) ⟨hxe, hxb⟩
    have hsubT : (⋃ (u : Section34VertexIndex 𝒦 𝒦') (_ : u.1 ⊆ e.1),
        section34VertexBallImage src f₁ u) ⊆
          section34FaceTorus (section34VertexBallImage src f₁) s :=
      iUnion₂_subset fun u hu y hy => mem_section34FaceTorus_iff.mpr ⟨u, hsubinc e u he hu, hy⟩
    exact Set.disjoint_left.mp disjoint_interior_frontier (interior_mono hsubT hint) (hJT hxJ)
  have hEbdE : ∀ e : Section34EdgeIndex 𝒦 𝒦',
      section34SplitDiskImage srcBd f₁ e ⊆ section34SplitDiskImage src f₁ e :=
    fun e => (hcut.isPLCellOn_splitDiskImage hf₁ e).boundary_subset
  choose pt hpt using fun e : {e : Section34EdgeIndex 𝒦 𝒦' // Section34Incident e.1 s.1} =>
    hJE e.1 e.2
  have hptJ : ∀ e, pt e ∈ J ∧ pt e ∈ section34SplitDiskImage srcBd f₁ e.1 := by
    intro e
    have h : pt e ∈ J ∩ section34SplitDiskImage srcBd f₁ e.1 := by
      rw [hpt e]
      exact mem_singleton _
    exact h
  have hmemE : ∀ (e : {e : Section34EdgeIndex 𝒦 𝒦' // Section34Incident e.1 s.1}) (x : M₂),
      x ∈ J → x ∈ section34SplitDiskImage src f₁ e.1 → x = pt e := by
    intro e x hxJ hxe
    have hx : x ∈ J ∩ section34SplitDiskImage srcBd f₁ e.1 := ⟨hxJ, hJEbd e.1 x hxJ hxe⟩
    rw [hpt e] at hx
    exact hx
  have hptV : ∀ (e : {e : Section34EdgeIndex 𝒦 𝒦' // Section34Incident e.1 s.1})
      (u : Section34VertexIndex 𝒦 𝒦'), u.1 ⊆ e.1.1 → pt e ∈ section34VertexBallImage src f₁ u := by
    intro e u hu
    obtain ⟨a, b, -, hab, hEeq⟩ := hcut.splitDiskImage_eq_inter hinj e.1
    have hpe := hEbdE e.1 (hptJ e).2
    rw [hEeq] at hpe
    rcases eq_or_eq_of_section34VertexIndex_subset e.1 hab hu with h | h
    · rw [h]
      exact hpe.1
    · rw [h]
      exact hpe.2
  have hpig : ∀ {β : Type} (a b x y z : β), (x = a ∨ x = b) → (y = a ∨ y = b) →
      (z = a ∨ z = b) → x = y ∨ x = z ∨ y = z := by
    intro β a b x y z hx hy hz
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
      first
        | exact Or.inl (hx.trans hy.symm)
        | exact Or.inr (Or.inl (hx.trans hz.symm))
        | exact Or.inr (Or.inr (hy.trans hz.symm))
  have _ : Finite {u : Section34VertexIndex 𝒦 𝒦' // Section34Incident u.1 s.1} :=
    (finite_setOf_section34Incident_graphIndex hsub (graphSkeletonSpace 𝒦) 1 s.2.1).to_subtype
  have hcJ : IsClosed (c '' J) := hJ.isPolyhedron.isClosed
  let X : {u : Section34VertexIndex 𝒦 𝒦' // Section34Incident u.1 s.1} → Set E3 :=
    fun u => c '' J ∩ c '' section34VertexBallImage src f₁ u.1
  have hX : ∀ u, IsClosed (X u) := fun u => hcJ.inter
    ((hVcell u.1).isCompact.image_of_continuousOn (c.continuousOn.mono (hVsrc u.1 u.2))).isClosed
  have hXJ : ∀ u, X u ⊆ c '' J := fun _ => inter_subset_left
  have hback : ∀ (u : Section34VertexIndex 𝒦 𝒦'), Section34Incident u.1 s.1 → ∀ y ∈ J,
      c y ∈ c '' section34VertexBallImage src f₁ u → y ∈ section34VertexBallImage src f₁ u := by
    intro u hu y hy hcy
    obtain ⟨z, hz, hzy⟩ := hcy
    have hzy' : z = y := c.injOn (hVsrc u hu hz) (hJc hy) hzy
    exact hzy' ▸ hz
  have hcover : c '' J ⊆ ⋃ u, X u := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, hxu⟩ := mem_section34FaceTorus_iff.mp (hJTs hx)
    exact mem_iUnion.mpr ⟨⟨u, hu⟩, mem_image_of_mem c hx, mem_image_of_mem c hxu⟩
  have hXne : ∀ u, X u ≠ c '' J := by
    intro u h
    obtain ⟨e, he, hne⟩ := exists_section34EdgeIndex_incident_not_subset hsub hmap s u.1 u.2
    have hpX : c (pt ⟨e, he⟩) ∈ X u := by
      rw [h]
      exact mem_image_of_mem c (hptJ ⟨e, he⟩).1
    have hpu := hback u.1 u.2 _ (hptJ ⟨e, he⟩).1 hpX.2
    exact hne (hcut.subset_of_mem_splitDiskImage hinj (hEbdE e (hptJ ⟨e, he⟩).2) hpu)
  let p : {e : Section34EdgeIndex 𝒦 𝒦' // Section34Incident e.1 s.1} → E3 := fun e => c (pt e)
  have hp : Function.Injective p := by
    intro e e' h
    have h' : pt e = pt e' := c.injOn (hJc (hptJ e).1) (hJc (hptJ e').1) h
    by_contra hee
    have hne : e.1 ≠ e'.1 := fun h'' => hee (Subtype.ext h'')
    exact Set.disjoint_left.mp (hcut.disjoint_splitDiskImage hinj hne) (hEbdE e.1 (hptJ e).2)
      (h' ▸ hEbdE e'.1 (hptJ e').2)
  have hpX : ∀ (u : {u : Section34VertexIndex 𝒦 𝒦' // Section34Incident u.1 s.1})
      (e : {e : Section34EdgeIndex 𝒦 𝒦' // Section34Incident e.1 s.1}),
      p e ∈ X u ↔ u.1.1 ⊆ e.1.1 := by
    intro u e
    constructor
    · intro h
      exact hcut.subset_of_mem_splitDiskImage hinj (hEbdE e.1 (hptJ e).2)
        (hback u.1 u.2 _ (hptJ e).1 h.2)
    · intro h
      exact ⟨mem_image_of_mem c (hptJ e).1, mem_image_of_mem c (hptV e u.1 h)⟩
  have hmeet : ∀ u u' : {u : Section34VertexIndex 𝒦 𝒦' // Section34Incident u.1 s.1},
      u ≠ u' → ∀ x ∈ X u ∩ X u',
      ∃ e : {e : Section34EdgeIndex 𝒦 𝒦' // Section34Incident e.1 s.1},
        u.1.1 ⊆ e.1.1 ∧ u'.1.1 ⊆ e.1.1 ∧ x = p e := by
    intro u u' huu x hx
    obtain ⟨y, hyJ, rfl⟩ := hx.1.1
    have hyu := hback u.1 u.2 y hyJ hx.1.2
    have hyu' := hback u'.1 u'.2 y hyJ hx.2.2
    have hne : u.1 ≠ u'.1 := fun h => huu (Subtype.ext h)
    obtain ⟨e, hye⟩ := hcut.exists_mem_splitDiskImage_of_ne hinj hne hyu hyu'
    have he := hEinc e y hyJ hye
    exact ⟨⟨e, he⟩, hcut.subset_of_mem_splitDiskImage hinj hye hyu,
      hcut.subset_of_mem_splitDiskImage hinj hye hyu', by rw [hmemE ⟨e, he⟩ y hyJ hye]⟩
  have hdeg : ∀ u : {u : Section34VertexIndex 𝒦 𝒦' // Section34Incident u.1 s.1},
      ∃ e₁ e₂ : {e : Section34EdgeIndex 𝒦 𝒦' // Section34Incident e.1 s.1},
        e₁ ≠ e₂ ∧ u.1.1 ⊆ e₁.1.1 ∧ u.1.1 ⊆ e₂.1.1 := by
    intro u
    obtain ⟨e₁, e₂, hne, hi₁, hi₂, hw₁, hw₂, -⟩ :=
      exists_section34EdgeIndex_pair_of_incident hsub hmap s u.1 u.2
    exact ⟨⟨e₁, hi₁⟩, ⟨e₂, hi₂⟩, fun h => hne (congrArg Subtype.val h), hw₁, hw₂⟩
  have hdeg₃ : ∀ (u : {u : Section34VertexIndex 𝒦 𝒦' // Section34Incident u.1 s.1})
      (g₁ g₂ g₃ : {e : Section34EdgeIndex 𝒦 𝒦' // Section34Incident e.1 s.1}),
      u.1.1 ⊆ g₁.1.1 → u.1.1 ⊆ g₂.1.1 → u.1.1 ⊆ g₃.1.1 → g₁ = g₂ ∨ g₁ = g₃ ∨ g₂ = g₃ := by
    intro u g₁ g₂ g₃ h₁ h₂ h₃
    obtain ⟨e₁, e₂, -, -, -, -, -, huniq⟩ :=
      exists_section34EdgeIndex_pair_of_incident hsub hmap s u.1 u.2
    rcases hpig e₁ e₂ g₁.1 g₂.1 g₃.1 (huniq g₁.1 g₁.2 h₁) (huniq g₂.1 g₂.2 h₂)
      (huniq g₃.1 g₃.2 h₃) with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))
  have hend : ∀ e : {e : Section34EdgeIndex 𝒦 𝒦' // Section34Incident e.1 s.1},
      ∃ u u' : {u : Section34VertexIndex 𝒦 𝒦' // Section34Incident u.1 s.1},
        u ≠ u' ∧ u.1.1 ⊆ e.1.1 ∧ u'.1.1 ⊆ e.1.1 := by
    intro e
    obtain ⟨a, b, hab, heab, -⟩ := hcut.splitDiskImage_eq_inter hinj e.1
    have ha : (a.1 : Set Ea) ⊆ e.1.1 := heab ▸ subset_union_left
    have hb : (b.1 : Set Ea) ⊆ e.1.1 := heab ▸ subset_union_right
    exact ⟨⟨a, ha.trans e.2⟩, ⟨b, hb.trans e.2⟩, fun h => hab (congrArg Subtype.val h),
      Finset.coe_subset.mp ha, Finset.coe_subset.mp hb⟩
  have hend₃ : ∀ (e : {e : Section34EdgeIndex 𝒦 𝒦' // Section34Incident e.1 s.1})
      (u₁ u₂ u₃ : {u : Section34VertexIndex 𝒦 𝒦' // Section34Incident u.1 s.1}),
      u₁.1.1 ⊆ e.1.1 → u₂.1.1 ⊆ e.1.1 → u₃.1.1 ⊆ e.1.1 → u₁ = u₂ ∨ u₁ = u₃ ∨ u₂ = u₃ := by
    intro e u₁ u₂ u₃ h₁ h₂ h₃
    obtain ⟨a, b, -, hab, -⟩ := hcut.splitDiskImage_eq_inter hinj e.1
    rcases hpig a b u₁.1 u₂.1 u₃.1 (eq_or_eq_of_section34VertexIndex_subset e.1 hab h₁)
      (eq_or_eq_of_section34VertexIndex_subset e.1 hab h₂)
      (eq_or_eq_of_section34VertexIndex_subset e.1 hab h₃) with h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Subtype.ext h))
  obtain ⟨e₁, e₂, hne, hi₁, hi₂, hw₁, hw₂, huniq⟩ :=
    exists_section34EdgeIndex_pair_of_incident hsub hmap s w hw
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := hJ.exists_isPLHomeomorphOn_Icc_of_cycle
    (X := X) (inc := fun u e => u.1.1 ⊆ e.1.1) hX hXJ hcover hXne hp hpX hmeet hdeg hdeg₃ hend
    hend₃ (u := ⟨w, hw⟩) (e₁ := ⟨e₁, hi₁⟩) (e₂ := ⟨e₂, hi₂⟩)
    (fun h => hne (congrArg Subtype.val h)) hw₁ hw₂
  have hXw : X ⟨w, hw⟩ = c '' (J ∩ section34VertexBallImage src f₁ w) :=
    (c.injOn.image_inter hJc (hVsrc w hw)).symm
  have hXt : X ⟨w, hw⟩ ⊆ c.target := by
    rw [hXw]
    rintro _ ⟨x, hx, rfl⟩
    exact c.map_source (hJc hx.1)
  have hcell := (isPLCellOn_one_of_isPLHomeomorphOn_Icc hγ).image_chart_symm hc hXt
  have hsymmX : c.symm '' X ⟨w, hw⟩ = J ∩ section34VertexBallImage src f₁ w := by
    rw [hXw]
    exact c.symm_image_image_of_subset_source (inter_subset_left.trans hJc)
  have hsymmB : c.symm '' {γ 0, γ 1} = {pt ⟨e₁, hi₁⟩, pt ⟨e₂, hi₂⟩} := by
    rw [hγ0, hγ1, image_pair]
    change {c.symm (c (pt ⟨e₁, hi₁⟩)), c.symm (c (pt ⟨e₂, hi₂⟩))} = _
    rw [c.left_inv (hJc (hptJ _).1), c.left_inv (hJc (hptJ _).1)]
  have hbd : J ∩ section34VertexBallImage src f₁ w ∩ ⋃ e, section34SplitDiskImage src f₁ e =
      {pt ⟨e₁, hi₁⟩, pt ⟨e₂, hi₂⟩} := by
    apply Subset.antisymm
    · rintro x ⟨⟨hxJ, hxw⟩, hxE⟩
      obtain ⟨e, hxe⟩ := mem_iUnion.mp hxE
      have he := hEinc e x hxJ hxe
      have hx := hmemE ⟨e, he⟩ x hxJ hxe
      rcases huniq e he (hcut.subset_of_mem_splitDiskImage hinj hxe hxw) with h | h
      · subst h
        exact Or.inl hx
      · subst h
        exact Or.inr hx
    · rintro x (rfl | rfl)
      · exact ⟨⟨(hptJ ⟨e₁, hi₁⟩).1, hptV ⟨e₁, hi₁⟩ w hw₁⟩,
          mem_iUnion.mpr ⟨e₁, hEbdE e₁ (hptJ ⟨e₁, hi₁⟩).2⟩⟩
      · exact ⟨⟨(hptJ ⟨e₂, hi₂⟩).1, hptV ⟨e₂, hi₂⟩ w hw₂⟩,
          mem_iUnion.mpr ⟨e₂, hEbdE e₂ (hptJ ⟨e₂, hi₂⟩).2⟩⟩
  refine ⟨by rw [hbd, ← hsymmX, ← hsymmB]; exact hcell, ?_⟩
  have hXwmeet : ∀ (u : {u : Section34VertexIndex 𝒦 𝒦' // Section34Incident u.1 s.1}),
      u ≠ ⟨w, hw⟩ → ∀ x ∈ X ⟨w, hw⟩ ∩ X u, x = p ⟨e₁, hi₁⟩ ∨ x = p ⟨e₂, hi₂⟩ := by
    intro u hu x hx
    obtain ⟨e, hwe, -, rfl⟩ := hmeet ⟨w, hw⟩ u (Ne.symm hu) x hx
    rcases huniq e.1 e.2 hwe with h | h
    · left
      rw [show e = ⟨e₁, hi₁⟩ from Subtype.ext h]
    · right
      rw [show e = ⟨e₂, hi₂⟩ from Subtype.ext h]
  let F' : Set E3 := ⋃ (u : {u : Section34VertexIndex 𝒦 𝒦' // Section34Incident u.1 s.1})
    (_ : u ≠ ⟨w, hw⟩), X u
  have hF'c : IsClosed F' := isClosed_iUnion_of_finite fun u => isClosed_iUnion_of_finite
    fun _ => hX u
  have hF'J : F' ⊆ c '' J := iUnion₂_subset fun u _ => hXJ u
  have hother : ∀ e : {e : Section34EdgeIndex 𝒦 𝒦' // Section34Incident e.1 s.1},
      w.1 ⊆ e.1.1 → p e ∈ F' := by
    intro e hwe
    obtain ⟨u, u', huu, hu, hu'⟩ := hend e
    have hwu : ∃ v : {u : Section34VertexIndex 𝒦 𝒦' // Section34Incident u.1 s.1},
        v ≠ ⟨w, hw⟩ ∧ v.1.1 ⊆ e.1.1 := by
      by_cases h : u = ⟨w, hw⟩
      · exact ⟨u', fun h' => huu (h.trans h'.symm), hu'⟩
      · exact ⟨u, h, hu⟩
    obtain ⟨v, hv, hve⟩ := hwu
    exact mem_iUnion₂.mpr ⟨v, hv, (hpX v e).mpr hve⟩
  have hpe : p ⟨e₁, hi₁⟩ ≠ p ⟨e₂, hi₂⟩ := fun h => hne (congrArg Subtype.val (hp h))
  have hloc : ∀ x ∈ F', x ≠ p ⟨e₁, hi₁⟩ → x ≠ p ⟨e₂, hi₂⟩ → F' ∈ 𝓝[c '' J] x := by
    intro x hx hx₁ hx₂
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hx
    have hxw : x ∉ X ⟨w, hw⟩ := fun hxw => by
      rcases hXwmeet u hu x ⟨hxw, hxu⟩ with h | h
      · exact hx₁ h
      · exact hx₂ h
    refine mem_nhdsWithin.mpr ⟨(X ⟨w, hw⟩)ᶜ, (hX _).isOpen_compl, hxw, fun y hy => ?_⟩
    obtain ⟨v, hyv⟩ := mem_iUnion.mp (hcover hy.2)
    have hv : v ≠ ⟨w, hw⟩ := fun h => hy.1 (h ▸ hyv)
    exact mem_iUnion₂.mpr ⟨v, hv, hyv⟩
  have hF'pre : IsPreconnected F' := by
    rcases hJ.eq_pair_or_eq_or_exists_arc_of_mem_nhdsWithin hF'c hF'J (hother _ hw₁)
      (hother _ hw₂) hpe hloc with hpair | hall | ⟨γ', hγ', -, -⟩
    · exfalso
      refine hXne ⟨w, hw⟩ (Subset.antisymm (hXJ _) fun y hy => ?_)
      obtain ⟨v, hyv⟩ := mem_iUnion.mp (hcover hy)
      by_cases hv : v = ⟨w, hw⟩
      · exact hv ▸ hyv
      · have hyF : y ∈ F' := mem_iUnion₂.mpr ⟨v, hv, hyv⟩
        rw [hpair] at hyF
        rcases hyF with h | h
        · rw [h, ← hγ0]
          exact hγ.bijOn.mapsTo ⟨le_rfl, zero_le_one⟩
        · rw [mem_singleton_iff.mp h, ← hγ1]
          exact hγ.bijOn.mapsTo ⟨zero_le_one, le_rfl⟩
    · exfalso
      have hmid : γ (1 / 2) ∈ X ⟨w, hw⟩ := hγ.bijOn.mapsTo ⟨by norm_num, by norm_num⟩
      have hmidF : γ (1 / 2) ∈ F' := by
        rw [hall]
        exact hXJ _ hmid
      obtain ⟨u, hu, hmu⟩ := mem_iUnion₂.mp hmidF
      rcases hXwmeet u hu _ ⟨hmid, hmu⟩ with h | h
      · rw [← hγ0] at h
        have := hγ.bijOn.injOn ⟨by norm_num, by norm_num⟩ ⟨le_rfl, zero_le_one⟩ h
        norm_num at this
      · rw [← hγ1] at h
        have := hγ.bijOn.injOn ⟨by norm_num, by norm_num⟩ ⟨zero_le_one, le_rfl⟩ h
        norm_num at this
    · rw [← hγ'.image_eq]
      exact isPreconnected_Icc.image γ' hγ'.isPiecewiseAffineOn.continuousOn
  have hF't : F' ⊆ c.target := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hF'J hy
    exact c.map_source (hJc hx)
  have hrest : c.symm '' F' = J ∩ ⋃ (u : Section34VertexIndex 𝒦 𝒦')
      (_ : Section34Incident u.1 s.1 ∧ u ≠ w), section34VertexBallImage src f₁ u := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.mp hz
      obtain ⟨y, hyJ, rfl⟩ := hzu.1
      rw [c.left_inv (hJc hyJ)]
      exact ⟨hyJ, mem_iUnion₂.mpr ⟨u.1, ⟨u.2, fun h => hu (Subtype.ext h)⟩,
        hback u.1 u.2 y hyJ hzu.2⟩⟩
    · rintro y ⟨hyJ, hyU⟩
      obtain ⟨u, ⟨hu, huw⟩, hyu⟩ := mem_iUnion₂.mp hyU
      refine ⟨c y, mem_iUnion₂.mpr ⟨⟨u, hu⟩, fun h => huw (congrArg Subtype.val h),
        mem_image_of_mem c hyJ, mem_image_of_mem c hyu⟩, c.left_inv (hJc hyJ)⟩
  rw [← hrest]
  exact hF'pre.image c.symm (c.continuousOn_symm.mono hF't)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34TraceArcs.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34FaceDisks.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section Diagram

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {h : M₁ → M₂} {η : M₁ → ℝ}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {H : Finset Ea → Set M₂}
  {cr : Section34VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}
  {tgtV tgtVBd : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {tgtE tgtEBd : Section34EdgeIndex 𝒦 𝒦' → Set M₂}
  {fbl fblBd tgtD tgtDBd : Section34SimplexIndex 𝒦 3 → Set M₂}
  {tgtA tgtABd : Section34ArcIndex 𝒦 𝒦' → Set M₂}
  {tgtP : Section34MarkIndex 𝒦 𝒦' → Set M₂}
  {tgtR tgtRBd : Section34SimplexIndex 𝒦 4 → Set M₂}
  {tgtX tgtXBd : Section34PatchIndex 𝒦 𝒦' → Set M₂}
  {tgtI tgtIBd : Section34EdgeArcIndex 𝒦 𝒦' → Set M₂}

theorem exists_section34FaceDisks
    (hdata : Section34NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁ tgtV tgtVBd tgtE tgtEBd
      fbl fblBd) :
    ∃ (tgtD tgtDBd : Section34SimplexIndex 𝒦 3 → Set M₂)
      (tgtA tgtABd : Section34ArcIndex 𝒦 𝒦' → Set M₂)
      (tgtP : Section34MarkIndex 𝒦 𝒦' → Set M₂),
      Section34FaceDiskFamily 𝒦 𝒦' tgtV tgtE tgtEBd fblBd tgtD tgtDBd tgtA tgtABd tgtP := by
  classical
  obtain ⟨hcut, hctrl, hgraph, hext, htrace, htgtV, htgtE, -, hEcell, -, -, -, hfcell, hfavoid,
    hfover, -, -⟩ := hdata
  obtain ⟨-, hsub, hmap, -⟩ := id hcut
  obtain ⟨-, -, hf₁, -⟩ := id hgraph
  have hinj : InjOn f₁ (section34CutNeighborhood src) := hf₁.injOn
  have hEc' : ∀ e, IsPLCellOn 2 (tgtE e) (section34SplitDiskImage srcBd f₁ e) := fun e => by
    rw [htgtE e]
    exact hcut.isPLCellOn_splitDiskImage hf₁ e
  have hV : tgtV = section34VertexBallImage src f₁ := funext htgtV
  have hE : tgtE = section34SplitDiskImage src f₁ := funext htgtE
  have hEBd : tgtEBd = section34SplitDiskImage srcBd f₁ :=
    funext fun e => (hEcell e).boundary_eq (hEc' e)
  subst hV hE hEBd
  obtain ⟨r, J, hr, hJs, hJd, hJU, hJT, hJe⟩ := htrace
  obtain ⟨hext1, -, -⟩ := hext
  obtain ⟨-, -, -, -, -, hchart⟩ := hctrl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcof⟩ :=
    id hcut
  have hchartS : ∀ s : Section34SimplexIndex 𝒦 3, ∃ c ∈ (plGroupoid 3).maximalAtlas M₂,
      fbl s ⊆ c.source ∧ section34FaceTorus (section34VertexBallImage src f₁) s ⊆ c.source := by
    intro s
    obtain ⟨t, hst⟩ := hcof s
    obtain ⟨c, hc, hHc⟩ := hchart t.1 t.2.1
    refine ⟨c, hc, fun x hx => hHc (interior_subset (hext1 t ?_)),
      fun x hx => hHc (interior_subset (hext1 t ?_))⟩
    · exact Or.inr (mem_iUnion₂.mpr ⟨s, hst, hx⟩)
    · obtain ⟨w, hw, hxw⟩ := mem_section34FaceTorus_iff.mp hx
      have hwt : Section34Incident w.1 t.1 :=
        Subset.trans hw (convexHull_min hst (convex_convexHull ℝ _))
      exact Or.inl (mem_iUnion₂.mpr ⟨⟨(t, w), hwt⟩, rfl, hxw⟩)
  choose c hc hfc hTc using hchartS
  have hfsub : ∀ s, fblBd s ⊆ fbl s := fun s => (hfcell s).boundary_subset
  have hVcell := hcut.isPLCellOn_vertexBallImage hf₁
  have hVcl : ∀ w, IsClosed (section34VertexBallImage src f₁ w) :=
    fun w => (hVcell w).isCompact.isClosed
  have hEbdE : ∀ e : Section34EdgeIndex 𝒦 𝒦',
      section34SplitDiskImage srcBd f₁ e ⊆ section34SplitDiskImage src f₁ e :=
    fun e => (hcut.isPLCellOn_splitDiskImage hf₁ e).boundary_subset
  have hJS : ∀ s, ∀ i < r s,
      J s i ⊆ fblBd s ∩ frontier (⋃ w, section34VertexBallImage src f₁ w) := by
    intro s i hi
    rw [hJU s]
    exact subset_iUnion₂ (s := fun i (_ : i < r s) => J s i) i hi
  have hJT' : ∀ s, ∀ i < r s,
      J s i ⊆ frontier (section34FaceTorus (section34VertexBallImage src f₁) s) := by
    intro s i hi
    have hsubJ := subset_iUnion₂ (s := fun i (_ : i < r s) => J s i) i hi
    rw [← hJT s] at hsubJ
    exact hsubJ.trans inter_subset_right
  have hJTs : ∀ s, ∀ i < r s, J s i ⊆ section34FaceTorus (section34VertexBallImage src f₁) s :=
    fun s i hi => (hJT' s i hi).trans (isClosed_section34FaceTorus hsub hVcl s).frontier_subset
  have hJc : ∀ s, ∀ i < r s, J s i ⊆ (c s).source := fun s i hi => (hJTs s i hi).trans (hTc s)
  have hJf : ∀ s, ∀ i < r s, J s i ⊆ fbl s :=
    fun s i hi => ((hJS s i hi).trans inter_subset_left).trans (hfsub s)
  have hball : ∀ s, IsPLBall 3 ((c s) '' fbl s) ∧ (c s) '' fblBd s = frontier ((c s) '' fbl s) :=
    fun s => (hfcell s).isPLBall_image_chart (hc s) (hfc s)
  have hsi : ∀ s {X : Set M₂}, X ⊆ (c s).source → (c s).symm '' ((c s) '' X) = X :=
    fun s _ hX => (c s).symm_image_image_of_subset_source hX
  have hft : ∀ s, (c s) '' fbl s ⊆ (c s).target := by
    rintro s _ ⟨x, hx, rfl⟩
    exact (c s).map_source (hfc s hx)
  have hJsph : ∀ s, ∀ i < r s, IsPLSphere 1 ((c s) '' J s i) := by
    intro s i hi
    refine (hJs s i hi).isPLSphere_image_of_mem_maximalAtlas (hc s) (hball s).1.isPolyhedron
      (hft s) fun x hx => ?_
    exact ⟨c s x, mem_image_of_mem _ (hJf s i hi hx), (c s).left_inv (hfc s (hJf s i hi hx))⟩
  have harcs : ∀ s, ∀ i < r s, ∀ w : Section34VertexIndex 𝒦 𝒦', Section34Incident w.1 s.1 →
      IsPLCellOn 1 (J s i ∩ section34VertexBallImage src f₁ w)
          (J s i ∩ section34VertexBallImage src f₁ w ∩ ⋃ e, section34SplitDiskImage src f₁ e) ∧
        IsPreconnected (J s i ∩ ⋃ (u : Section34VertexIndex 𝒦 𝒦')
          (_ : Section34Incident u.1 s.1 ∧ u ≠ w), section34VertexBallImage src f₁ u) :=
    fun s i hi w hw => hcut.isPLCellOn_inter_vertexBallImage_of_chart hf₁ (hc s) (hTc s)
      (hJsph s i hi) (hJf s i hi) (fun w hw => hfavoid s w hw) (hJT' s i hi) (hJe s i hi) hw
  have hmemV : ∀ (e : Section34EdgeIndex 𝒦 𝒦') (u : Section34VertexIndex 𝒦 𝒦') (x : M₂),
      x ∈ section34SplitDiskImage src f₁ e → u.1 ⊆ e.1 → x ∈ section34VertexBallImage src f₁ u := by
    intro e u x hx hu
    obtain ⟨a, b, -, hab, hEeq⟩ := hcut.splitDiskImage_eq_inter hinj e
    rw [hEeq] at hx
    rcases eq_or_eq_of_section34VertexIndex_subset e hab hu with h | h
    · rw [h]
      exact hx.1
    · rw [h]
      exact hx.2
  have hdisk : ∀ s : Section34SimplexIndex 𝒦 3, ∃ i < r s, ∃ D : Set M₂, IsPLCellOn 2 D (J s i) ∧
      D ⊆ fblBd s ∧ D ∩ ⋃ w, section34VertexBallImage src f₁ w = J s i := by
    intro s
    have _ : Nonempty (Fin (r s)) := ⟨⟨0, hr s⟩⟩
    have hS' : IsPLSphere 2 ((c s) '' fblBd s) := by
      rw [(hball s).2]
      exact (hball s).1.isPLSphere_frontier
    obtain ⟨k, D', q, hq, hD'S, hqJ, hD'k⟩ := hS'.exists_innermost_disk
      (J := fun k : Fin (r s) => (c s) '' J s k) (fun k => hJsph s k k.2)
      (fun k => image_mono ((hJS s k k.2).trans inter_subset_left)) (fun k k' hkk' => by
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
        have hx'x : x' = x := (c s).injOn (hJc s k' k'.2 hx') (hJc s k k.2 hx) hxx'
        exact Set.disjoint_left.mp (hJd s k k.2 k' k'.2 fun h => hkk' (Fin.ext h)) hx
          (hx'x ▸ hx'))
    have hqJ' : q '' stdSimplexBoundary 2 = (c s) '' J s k := hqJ
    have hfbt : (c s) '' fblBd s ⊆ (c s).target := (image_mono (hfsub s)).trans (hft s)
    have hD't : D' ⊆ (c s).target := hD'S.trans hfbt
    have hJ'D' : (c s) '' J s k ⊆ D' := by
      rw [← hqJ', ← hq.image_eq]
      exact image_mono fun x hx => hx.1
    have hDcell : IsPLCellOn 2 ((c s).symm '' D') (J s k) := by
      have hcell := (isPLCellOn_id_of_isPLBall hq).image_chart_symm (hc s) hD't
      rwa [hqJ', hsi s (hJc s k k.2)] at hcell
    have hDS : (c s).symm '' D' ⊆ fblBd s :=
      (image_mono hD'S).trans (hsi s ((hfsub s).trans (hfc s))).subset
    have hJD : J s k ⊆ (c s).symm '' D' := by
      rw [← hsi s (hJc s k k.2)]
      exact image_mono hJ'D'
    have hinjD' : InjOn (c s).symm D' :=
      (c s).symm.injOn.mono (by rw [OpenPartialHomeomorph.symm_source]; exact hD't)
    have hpre : IsPreconnected ((c s).symm '' D' \ J s k) := by
      have h1 : q '' openSimplex (stdVertices 1) = D' \ q '' stdSimplexBoundary 2 :=
        IsPLHomeomorphOn.image_openSimplex_stdVertices hq
      have h2 : IsPreconnected (D' \ (c s) '' J s k) := by
        rw [← hqJ', ← h1]
        exact (convex_openSimplex _).isPreconnected.image q
          (hq.isPiecewiseAffineOn.continuousOn.mono openSimplex_stdVertices_subset_stdSimplex)
      have h3 := h2.image (c s).symm ((c s).continuousOn_symm.mono (sdiff_subset.trans hD't))
      rwa [hinjD'.image_sdiff_subset hJ'D', hsi s (hJc s k k.2)] at h3
    have hfr : Disjoint ((c s).symm '' D' \ J s k)
        (frontier (⋃ w, section34VertexBallImage src f₁ w)) := by
      refine Set.disjoint_left.mpr fun y hy hyU => ?_
      have hyJ : y ∈ ⋃ i < r s, J s i := by
        rw [← hJU s]
        exact ⟨hDS hy.1, hyU⟩
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hyJ
      by_cases hik : i = k.val
      · subst hik
        exact hy.2 hyi
      · obtain ⟨z, hz, hzy⟩ := hy.1
        have hz' : z ∈ (c s) '' J s i := ⟨y, hyi, by rw [← hzy]; exact (c s).right_inv (hD't hz)⟩
        exact Set.disjoint_left.mp (hD'k ⟨i, hi⟩ fun h => hik (congrArg Fin.val h)) hz hz'
    have hJU' : J s k ⊆ ⋃ w, section34VertexBallImage src f₁ w := fun x hx => by
      obtain ⟨w, -, hxw⟩ := mem_section34FaceTorus_iff.mp (hJTs s k k.2 hx)
      exact mem_iUnion.mpr ⟨w, hxw⟩
    refine ⟨k, k.2, (c s).symm '' D', hDcell, hDS,
      Subset.antisymm (fun y hy => ?_) (subset_inter hJD hJU')⟩
    by_contra hyk
    have hDU : (c s).symm '' D' \ J s k ⊆ ⋃ w, section34VertexBallImage src f₁ w :=
      IsPreconnected.subset_of_disjoint_frontier hpre ⟨y, ⟨hy.1, hyk⟩, hy.2⟩ hfr
    have hDinc : ∀ z ∈ (c s).symm '' D', ∃ w : Section34VertexIndex 𝒦 𝒦',
        Section34Incident w.1 s.1 ∧ z ∈ section34VertexBallImage src f₁ w := by
      intro z hz
      have hzU : z ∈ ⋃ w, section34VertexBallImage src f₁ w := by
        by_cases hzk : z ∈ J s k
        · exact hJU' hzk
        · exact hDU ⟨hz, hzk⟩
      obtain ⟨w, hzw⟩ := mem_iUnion.mp hzU
      refine ⟨w, ?_, hzw⟩
      by_contra hn
      have hmem : z ∈ fbl s ∩ section34VertexBallImage src f₁ w := ⟨hfsub s (hDS hz), hzw⟩
      rw [hfavoid s w hn] at hmem
      exact hmem
    obtain ⟨x₀, hx₀⟩ : (J s k).Nonempty := by
      obtain ⟨_, x₀, hx₀, -⟩ := (hJsph s k k.2).nonempty
      exact ⟨x₀, hx₀⟩
    obtain ⟨a, ha, -⟩ := mem_section34FaceTorus_iff.mp (hJTs s k k.2 hx₀)
    obtain ⟨e₀, e₁, he, hi₀, hi₁, ha₀, ha₁, huniq⟩ :=
      exists_section34EdgeIndex_pair_of_incident hsub hmap s a ha
    obtain ⟨hcellA, hpreB⟩ := harcs s k k.2 a ha
    obtain ⟨p₀, hp₀⟩ := hJe s k k.2 e₀ hi₀
    obtain ⟨p₁, hp₁⟩ := hJe s k k.2 e₁ hi₁
    have hp₀J : p₀ ∈ J s k ∩ section34SplitDiskImage srcBd f₁ e₀ := by
      rw [hp₀]
      exact mem_singleton _
    have hp₁J : p₁ ∈ J s k ∩ section34SplitDiskImage srcBd f₁ e₁ := by
      rw [hp₁]
      exact mem_singleton _
    have hsubinc : ∀ (e : Section34EdgeIndex 𝒦 𝒦') (u : Section34VertexIndex 𝒦 𝒦'),
        Section34Incident e.1 s.1 → u.1 ⊆ e.1 → Section34Incident u.1 s.1 :=
      fun _ _ he hu => (Finset.coe_subset.mpr hu).trans he
    have hother : ∀ (e : Section34EdgeIndex 𝒦 𝒦'), Section34Incident e.1 s.1 → a.1 ⊆ e.1 →
        ∀ x ∈ section34SplitDiskImage src f₁ e, x ∈ ⋃ (u : Section34VertexIndex 𝒦 𝒦')
          (_ : Section34Incident u.1 s.1 ∧ u ≠ a), section34VertexBallImage src f₁ u := by
      intro e he hae x hx
      obtain ⟨u, u', huu, heu, hEeq⟩ := hcut.splitDiskImage_eq_inter hinj e
      have hue : u.1 ⊆ e.1 := Finset.coe_subset.mp (heu ▸ subset_union_left)
      have hu'e : u'.1 ⊆ e.1 := Finset.coe_subset.mp (heu ▸ subset_union_right)
      rw [hEeq] at hx
      by_cases hua : u = a
      · exact mem_iUnion₂.mpr ⟨u', ⟨hsubinc e u' he hu'e, fun h => huu (hua.trans h.symm)⟩,
          hx.2⟩
      · exact mem_iUnion₂.mpr ⟨u, ⟨hsubinc e u he hue, hua⟩, hx.1⟩
    set T' := ⋃ (u : Section34VertexIndex 𝒦 𝒦') (_ : Section34Incident u.1 s.1 ∧ u ≠ a),
      section34VertexBallImage src f₁ u
    have hmeetA : section34VertexBallImage src f₁ a ∩ T' ⊆
        section34SplitDiskImage src f₁ e₀ ∪ section34SplitDiskImage src f₁ e₁ := by
      rintro x ⟨hxa, hxT⟩
      obtain ⟨u, ⟨hu, hua⟩, hxu⟩ := mem_iUnion₂.mp hxT
      obtain ⟨f, hxf⟩ := hcut.exists_mem_splitDiskImage_of_ne hinj (Ne.symm hua) hxa hxu
      have haf := hcut.subset_of_mem_splitDiskImage hinj hxf hxa
      have huf := hcut.subset_of_mem_splitDiskImage hinj hxf hxu
      obtain ⟨a', b', -, hab', -⟩ := hcut.splitDiskImage_eq_inter hinj f
      have hfinc : Section34Incident f.1 s.1 := by
        change (f.1 : Set Ea) ⊆ convexHull ℝ (s.1 : Set Ea)
        rw [hab']
        rcases eq_or_eq_of_section34VertexIndex_subset f hab' haf with h1 | h1 <;>
          rcases eq_or_eq_of_section34VertexIndex_subset f hab' huf with h2 | h2
        · exact absurd (h2.trans h1.symm) hua
        · rw [← h1, ← h2]
          exact union_subset ha hu
        · rw [← h1, ← h2]
          exact union_subset hu ha
        · exact absurd (h2.trans h1.symm) hua
      rcases huniq f hfinc haf with h | h
      · rw [h] at hxf
        exact Or.inl hxf
      · rw [h] at hxf
        exact Or.inr hxf
    have hfinW := finite_setOf_section34Incident_graphIndex hsub (graphSkeletonSpace 𝒦) 1 s.2.1
    have hfin' : {u : Section34VertexIndex 𝒦 𝒦' | Section34Incident u.1 s.1 ∧ u ≠ a}.Finite :=
      hfinW.subset fun _ hu => hu.1
    have hT'cpt : IsCompact T' := hfin'.isCompact_biUnion fun u _ => (hVcell u).isCompact
    have hVas : section34VertexBallImage src f₁ a ⊆ (c s).source := fun x hx =>
      hTc s (mem_section34FaceTorus_iff.mpr ⟨a, ha, hx⟩)
    have hT's : T' ⊆ (c s).source := by
      intro x hx
      obtain ⟨u, ⟨hu, -⟩, hxu⟩ := mem_iUnion₂.mp hx
      exact hTc s (mem_section34FaceTorus_iff.mpr ⟨u, hu, hxu⟩)
    have hEa : ∀ e : Section34EdgeIndex 𝒦 𝒦', a.1 ⊆ e.1 →
        section34SplitDiskImage src f₁ e ⊆ section34VertexBallImage src f₁ a :=
      fun e hae x hx => hmemV e a x hx hae
    have hp₀a : p₀ ∈ section34VertexBallImage src f₁ a := hEa e₀ ha₀ (hEbdE e₀ hp₀J.2)
    have hp₁a : p₁ ∈ section34VertexBallImage src f₁ a := hEa e₁ ha₁ (hEbdE e₁ hp₁J.2)
    have hp₀T : p₀ ∈ T' := hother e₀ hi₀ ha₀ p₀ (hEbdE e₀ hp₀J.2)
    have hp₁T : p₁ ∈ T' := hother e₁ hi₁ ha₁ p₁ (hEbdE e₁ hp₁J.2)
    have hcpt : ∀ {X : Set M₂}, IsCompact X → X ⊆ (c s).source → IsClosed ((c s) '' X) :=
      fun hX hXs => (hX.image_of_continuousOn ((c s).continuousOn.mono hXs)).isClosed
    have hDcc : (c s) '' ((c s).symm '' D') = D' := by
      refine Subset.antisymm ?_ fun z hz => ⟨(c s).symm z, mem_image_of_mem _ hz,
        (c s).right_inv (hD't hz)⟩
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [(c s).right_inv (hD't hz)]
      exact hz
    refine IsPLBall.not_subset_union_of_joined_twice (n := 2) (D := D') ⟨q, hq⟩
      (hcpt (hVcell a).isCompact hVas) (hcpt hT'cpt hT's)
      (hcpt (hcut.isPLCellOn_splitDiskImage hf₁ e₀).isCompact ((hEa e₀ ha₀).trans hVas))
      (hcpt (hcut.isPLCellOn_splitDiskImage hf₁ e₁).isCompact ((hEa e₁ ha₁).trans hVas))
      ((hcut.disjoint_splitDiskImage hinj he).image (c s).injOn
        ((hEa e₀ ha₀).trans hVas) ((hEa e₁ ha₁).trans hVas)) ?_
      (hcellA.isConnected.isPreconnected.image (c s) ((c s).continuousOn.mono
        (inter_subset_right.trans hVas))) (image_mono inter_subset_right)
      ((image_mono (inter_subset_left.trans hJD)).trans hDcc.subset)
      (hpreB.image (c s) ((c s).continuousOn.mono (inter_subset_right.trans hT's)))
      (image_mono inter_subset_right)
      ((image_mono (inter_subset_left.trans hJD)).trans hDcc.subset)
      (p₀ := (c s) p₀) (p₁ := (c s) p₁)
      ⟨⟨mem_image_of_mem _ ⟨hp₀J.1, hp₀a⟩, mem_image_of_mem _ ⟨hp₀J.1, hp₀T⟩⟩,
        mem_image_of_mem _ (hEbdE e₀ hp₀J.2)⟩
      ⟨⟨mem_image_of_mem _ ⟨hp₁J.1, hp₁a⟩, mem_image_of_mem _ ⟨hp₁J.1, hp₁T⟩⟩,
        mem_image_of_mem _ (hEbdE e₁ hp₁J.2)⟩ ?_
    · rw [← (c s).injOn.image_inter hVas hT's, ← image_union]
      exact image_mono hmeetA
    · rw [← hDcc, ← image_union]
      refine image_mono fun z hz => ?_
      obtain ⟨w, hw, hzw⟩ := hDinc z hz
      by_cases hwa : w = a
      · exact Or.inl (hwa ▸ hzw)
      · exact Or.inr (mem_iUnion₂.mpr ⟨w, ⟨hw, hwa⟩, hzw⟩)
  choose ι hι D hDcell hDS hDU using hdisk
  refine ⟨D, fun s => J s (ι s),
    fun a => J a.1.1 (ι a.1.1) ∩ section34VertexBallImage src f₁ a.1.2,
    fun a => J a.1.1 (ι a.1.1) ∩ section34VertexBallImage src f₁ a.1.2 ∩
      ⋃ e, section34SplitDiskImage src f₁ e,
    fun p => J p.1.1 (ι p.1.1) ∩ section34SplitDiskImage srcBd f₁ p.1.2,
    hDcell, hDS, hDU, fun s => (hJS s _ (hι s)).trans inter_subset_right, ?_,
    fun a => (harcs a.1.1 _ (hι a.1.1) a.1.2 a.2).1, fun _ => rfl, ?_, ?_, fun _ => rfl, ?_,
    fun _ => rfl⟩
  · intro s s' hss
    refine Set.disjoint_left.mpr fun y hy hy' => ?_
    have hyi : y ∈ interior (⋃ w, section34VertexBallImage src f₁ w) :=
      hfover s s' hss ⟨hfsub s (hDS s hy), hfsub s' (hDS s' hy')⟩
    have hyJ : y ∈ J s (ι s) := by
      rw [← hDU s]
      exact ⟨hy, interior_subset hyi⟩
    exact Set.disjoint_left.mp disjoint_interior_frontier hyi
      (((hJS s _ (hι s)).trans inter_subset_right) hyJ)
  · intro s w hw
    refine eq_empty_of_subset_empty fun y hy => ?_
    rw [← hfavoid s w hw]
    exact ⟨hfsub s (hDS s hy.1), hy.2⟩
  · intro p
    obtain ⟨x, hx⟩ := hJe p.1.1 _ (hι p.1.1) p.1.2 p.2
    have hxJ : x ∈ J p.1.1 (ι p.1.1) := by
      have hx' : x ∈ J p.1.1 (ι p.1.1) ∩ section34SplitDiskImage srcBd f₁ p.1.2 := by
        rw [hx]
        exact mem_singleton x
      exact hx'.1
    have hxc : x ∈ (c p.1.1).source := hJc _ _ (hι _) hxJ
    have hc0 : IsPLCellOn 0 ({(c p.1.1) x} : Set (EuclideanSpace ℝ (Fin 3)))
        ((fun _ : Fin 1 → ℝ => (c p.1.1) x) '' stdSimplexBoundary 0) :=
      isPLCellOn_id_of_isPLBall (isPLHomeomorphOn_const_stdSimplex_fin_one ((c p.1.1) x))
    rw [stdSimplexBoundary_zero, image_empty] at hc0
    have hcell := hc0.image_chart_symm (hc p.1.1)
      (singleton_subset_iff.mpr ((c p.1.1).map_source hxc))
    rw [image_singleton, (c p.1.1).left_inv hxc, image_empty] at hcell
    change IsPLCellOn 0 (J p.1.1 (ι p.1.1) ∩ section34SplitDiskImage srcBd f₁ p.1.2) ∅
    rw [hx]
    exact hcell
  · intro s e he
    obtain ⟨a, b, -, hab, hEeq⟩ := hcut.splitDiskImage_eq_inter hinj e
    have hn : ¬ Section34Incident a.1 s.1 ∨ ¬ Section34Incident b.1 s.1 := by
      by_cases ha : Section34Incident a.1 s.1
      · refine Or.inr fun hb => he ?_
        change (e.1 : Set Ea) ⊆ convexHull ℝ (s.1 : Set Ea)
        rw [hab]
        exact union_subset ha hb
      · exact Or.inl ha
    refine eq_empty_of_subset_empty fun y hy => ?_
    have hyE : y ∈ section34SplitDiskImage src f₁ e := hEbdE e hy.2
    rw [hEeq] at hyE
    have hyf : y ∈ fbl s := hJf s _ (hι s) hy.1
    rcases hn with hn | hn
    · rw [← hfavoid s a hn]
      exact ⟨hyf, hyE.1⟩
    · rw [← hfavoid s b hn]
      exact ⟨hyf, hyE.2⟩

end Diagram

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34FaceDisks.lean ======
