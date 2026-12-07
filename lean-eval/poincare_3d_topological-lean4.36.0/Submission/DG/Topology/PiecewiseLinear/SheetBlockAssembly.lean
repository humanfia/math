-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/StableCrossingBlockTransfer.lean, DifferentialGeometry/Topology/PiecewiseLinear/KinkedBlockCoordinates.lean, DifferentialGeometry/Topology/PiecewiseLinear/StableCrossingBlockRecentre.lean, DifferentialGeometry/Topology/PiecewiseLinear/SheetBlockAssembly.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.StableCrossingBlock
import Submission.DG.Topology.PiecewiseLinear.PieceRestrict
import Submission.DG.Topology.PiecewiseLinear.PolyhedralSeparation
import Submission.DG.Topology.PiecewiseLinear.PLPath
import Submission.DG.Topology.PiecewiseLinear.Product
import Submission.DG.Topology.PiecewiseLinear.PLPiece
import Submission.DG.Topology.PiecewiseLinear.PLImage

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/StableCrossingBlockTransfer.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

section PL

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem IsPLHomeomorphOn.inter_preimage_of_isPolyhedron [FiniteDimensional ℝ E] {p : E → F}
    {s : Set E} (h : IsPLHomeomorphOn p s (p '' s)) {P : Set F} (hP : IsPolyhedron P) :
    IsPLHomeomorphOn p (s ∩ p ⁻¹' P) (p '' (s ∩ p ⁻¹' P)) := by
  have hinj : InjOn p (s ∩ p ⁻¹' P) := h.bijOn.injOn.mono inter_subset_left
  refine ⟨hinj.bijOn_image, h.isPiecewiseAffineOn.inter_preimage_of_isPolyhedron hP, ?_⟩
  have himg : p '' (s ∩ p ⁻¹' P) = p '' s ∩ P := image_inter_preimage p s P
  rw [himg]
  refine (h.isPiecewiseAffineOn_invFunOn.inter_of_isPolyhedron hP).congr fun y hy => ?_
  have hy' : y ∈ p '' (s ∩ p ⁻¹' P) := himg ▸ hy
  have h1 : Function.invFunOn p (s ∩ p ⁻¹' P) y ∈ s ∩ p ⁻¹' P :=
    hinj.bijOn_image.surjOn.mapsTo_invFunOn hy'
  have h2 : p (Function.invFunOn p (s ∩ p ⁻¹' P) y) = y :=
    hinj.bijOn_image.invOn_invFunOn.2 hy'
  have h3 : Function.invFunOn p s y ∈ s := h.bijOn.surjOn.mapsTo_invFunOn hy.1
  have h4 : p (Function.invFunOn p s y) = y := h.bijOn.invOn_invFunOn.2 hy.1
  exact h.bijOn.injOn h1.1 h3 (h2.trans h4.symm)

theorem IsPLHomeomorphOn.comp_of_univ [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    {p : E → F} {s : Set E} {t : Set F} (h : IsPLHomeomorphOn p s t) {Φ : F → G}
    (hΦ : IsPLHomeomorphOn Φ univ univ) : IsPLHomeomorphOn (Φ ∘ p) s (Φ '' t) := by
  have hΦt : BijOn Φ t (Φ '' t) := (hΦ.bijOn.injOn.mono (subset_univ t)).bijOn_image
  have hbij : BijOn (Φ ∘ p) s (Φ '' t) := hΦt.comp h.bijOn
  refine ⟨hbij, ?_, ?_⟩
  · have hc := hΦ.isPiecewiseAffineOn.comp h.isPiecewiseAffineOn
    rwa [preimage_univ, inter_univ] at hc
  · have hc := h.isPiecewiseAffineOn_invFunOn.comp hΦ.isPiecewiseAffineOn_invFunOn
    have hset : univ ∩ Function.invFunOn Φ univ ⁻¹' t = Φ '' t := by
      ext z
      constructor
      · rintro ⟨-, hz⟩
        exact ⟨_, hz, hΦ.bijOn.invOn_invFunOn.2 (mem_univ z)⟩
      · rintro ⟨w, hw, rfl⟩
        refine ⟨mem_univ _, ?_⟩
        rw [mem_preimage, hΦ.bijOn.invOn_invFunOn.1 (mem_univ w)]
        exact hw
    rw [hset] at hc
    refine hc.congr fun z hz => ?_
    have h1 : Function.invFunOn (Φ ∘ p) s z ∈ s := hbij.surjOn.mapsTo_invFunOn hz
    have h2 : Φ (p (Function.invFunOn (Φ ∘ p) s z)) = z := hbij.invOn_invFunOn.2 hz
    have hψ : Function.invFunOn Φ univ z ∈ t := by
      obtain ⟨w, hw, rfl⟩ := hz
      rw [hΦ.bijOn.invOn_invFunOn.1 (mem_univ w)]
      exact hw
    have h3 : Function.invFunOn p s (Function.invFunOn Φ univ z) ∈ s :=
      h.bijOn.surjOn.mapsTo_invFunOn hψ
    have h4 : p (Function.invFunOn p s (Function.invFunOn Φ univ z)) =
        Function.invFunOn Φ univ z := h.bijOn.invOn_invFunOn.2 hψ
    have h5 : Φ (Function.invFunOn Φ univ z) = z := hΦ.bijOn.invOn_invFunOn.2 (mem_univ z)
    refine h.bijOn.injOn h1 h3 (hΦ.bijOn.injOn (mem_univ _) (mem_univ _) ?_)
    rw [h2, Function.comp_apply, h4, h5]

theorem IsPLHomeomorphOn.image_mem_nhds_of_univ [FiniteDimensional ℝ G] {Φ : F → G}
    (hΦ : IsPLHomeomorphOn Φ univ univ) {q : F} {V : Set F} (hV : V ∈ 𝓝 q) :
    Φ '' V ∈ 𝓝 (Φ q) := by
  have hψc : Continuous (Function.invFunOn Φ univ) :=
    continuousOn_univ.mp hΦ.isPiecewiseAffineOn_invFunOn.continuousOn
  have hψq : Function.invFunOn Φ univ (Φ q) = q := hΦ.bijOn.invOn_invFunOn.1 (mem_univ q)
  refine Filter.mem_of_superset (hψc.continuousAt.preimage_mem_nhds (by rwa [hψq])) ?_
  intro z hz
  exact ⟨_, hz, hΦ.bijOn.invOn_invFunOn.2 (mem_univ z)⟩

end PL

def blockSwap : ℝ × ℝ × ℝ ≃ᵃ[ℝ] ℝ × ℝ × ℝ :=
  (LinearEquiv.ofInvolutive
    ((LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)).prod
      ((LinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ))))
    fun _ => rfl).toAffineEquiv

theorem blockSwap_apply (w : ℝ × ℝ × ℝ) : blockSwap w = (w.2.1, w.1, w.2.2) :=
  rfl

theorem blockSwap_mem_blockBox_iff {r tlo : ℝ} {w : ℝ × ℝ × ℝ} :
    blockSwap w ∈ blockBox r tlo ↔ w ∈ blockBox r tlo := by
  rw [blockSwap_apply]
  simp only [blockBox, mem_ofPred_eq]
  exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩

section Ambient

variable {M : Type u} [TopologicalSpace M]

theorem chartBlock_trans_blockSwap (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r tlo : ℝ) :
    chartBlock ec (A.trans blockSwap) r tlo = chartBlock ec A r tlo := by
  ext z
  simp only [chartBlock, mem_inter_iff, mem_preimage, AffineEquiv.coe_trans, Function.comp_apply,
    blockSwap_mem_blockBox_iff]

theorem innerChartBlock_trans_blockSwap
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (r tlo : ℝ) :
    innerChartBlock ec (A.trans blockSwap) r tlo = innerChartBlock ec A r tlo :=
  chartBlock_trans_blockSwap ec A (r / 2) (tlo / 2)

theorem blockSheetProjA_trans_blockSwap
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) (f : EuclideanSpace ℝ (Fin 2) → M) :
    blockSheetProjA ec (A.trans blockSwap) f = blockSheetProjB ec A f :=
  rfl

theorem blockSheetProjA_transfer {f : EuclideanSpace ℝ (Fin 2) → M}
    {S SA : Set (EuclideanSpace ℝ (Fin 2))}
    {ec ec' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {A A' : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo r' tlo' : ℝ}
    {a a' : ℝ × ℝ → ℝ} {α β γ : ℝ → ℝ}
    (hpre : ∀ x ∈ SA, f x ∈ chartBlock ec A r tlo)
    (hgraph : ∀ x ∈ SA, (A (ec (f x))).1 = a ((A (ec (f x))).2.1, (A (ec (f x))).2.2))
    (hpl : IsPLHomeomorphOn (blockSheetProjA ec A f) SA (blockSheetProjA ec A f '' SA))
    (hΦ : IsPLHomeomorphOn (fun q : ℝ × ℝ => (q.1 + β q.2, γ q.2)) univ univ)
    (hg : IsPiecewiseAffineOn (fun q : ℝ × ℝ => a q + α q.2) univ)
    (ha'eq : ∀ v t, a' (v + β t, γ t) = a (v, t) + α t)
    (hr' : 0 < r') (htlo' : tlo' = -r' ∨ tlo' = 0)
    (hlow : tlo' = 0 → tlo = 0 ∧ ∀ t, 0 ≤ γ t ↔ 0 ≤ t)
    (hrel : ∀ z ∈ chartBlock ec A r tlo, z ∈ chartBlock ec' A' r' tlo' ↔
      ((A (ec z)).1 + α (A (ec z)).2.2, (A (ec z)).2.1 + β (A (ec z)).2.2,
        γ (A (ec z)).2.2) ∈ blockBox r' tlo')
    (heq : ∀ z ∈ chartBlock ec' A' r' tlo', A' (ec' z) =
      ((A (ec z)).1 + α (A (ec z)).2.2, (A (ec z)).2.1 + β (A (ec z)).2.2, γ (A (ec z)).2.2))
    (hgood : ∀ x ∈ SA, f x ∈ innerChartBlock ec' A' r' tlo' → SA ∈ 𝓝[S] x ∧
      ∃ U ∈ 𝓝 (blockSheetProjA ec A f x), U ∩ (fun q : ℝ × ℝ => (q.1 + β q.2, γ q.2)) ⁻¹'
        blockHalfPlane tlo' ⊆ blockSheetProjA ec A f '' SA) :
    (∀ x ∈ SA ∩ f ⁻¹' chartBlock ec' A' r' tlo', (A' (ec' (f x))).1 =
        a' ((A' (ec' (f x))).2.1, (A' (ec' (f x))).2.2)) ∧
      IsPLHomeomorphOn (blockSheetProjA ec' A' f) (SA ∩ f ⁻¹' chartBlock ec' A' r' tlo')
        (blockSheetProjA ec' A' f '' (SA ∩ f ⁻¹' chartBlock ec' A' r' tlo')) ∧
      ∀ x ∈ SA ∩ f ⁻¹' chartBlock ec' A' r' tlo', f x ∈ innerChartBlock ec' A' r' tlo' →
        SA ∩ f ⁻¹' chartBlock ec' A' r' tlo' ∈ 𝓝[S] x ∧
          blockSheetProjA ec' A' f '' (SA ∩ f ⁻¹' chartBlock ec' A' r' tlo') ∈
            𝓝[blockHalfPlane tlo'] (blockSheetProjA ec' A' f x) := by
  set Φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 + β q.2, γ q.2)
  set g : ℝ × ℝ → ℝ := fun q => a q + α q.2
  set N := chartBlock ec' A' r' tlo'
  set pA := blockSheetProjA ec A f
  have hA : ∀ x ∈ SA, A (ec (f x)) = (a (pA x), pA x) := fun x hx => Prod.ext (hgraph x hx) rfl
  have hmemN : ∀ x ∈ SA, f x ∈ N ↔ (g (pA x), Φ (pA x)) ∈ blockBox r' tlo' := by
    intro x hx
    have h := hrel (f x) (hpre x hx)
    rw [hA x hx] at h
    exact h
  have hA' : ∀ x ∈ SA, f x ∈ N → A' (ec' (f x)) = (g (pA x), Φ (pA x)) := by
    intro x hx hxN
    exact (heq _ hxN).trans (congrArg
      (fun w : ℝ × ℝ × ℝ => (w.1 + α w.2.2, w.2.1 + β w.2.2, γ w.2.2)) (hA x hx))
  have hproj' : ∀ x ∈ SA, f x ∈ N → blockSheetProjA ec' A' f x = Φ (pA x) := by
    intro x hx hxN
    simp only [blockSheetProjA, hA' x hx hxN, Prod.mk.eta]
  have himage : blockSheetProjA ec' A' f '' (SA ∩ f ⁻¹' N) = Φ '' (pA '' (SA ∩ f ⁻¹' N)) := by
    rw [image_image]
    exact image_congr fun x hx => hproj' x hx.1 hx.2
  set P : Set (ℝ × ℝ) := {q | (g q, Φ q) ∈ blockBox r' tlo'} with hPdef
  have hSA' : SA ∩ f ⁻¹' N = SA ∩ pA ⁻¹' P := by
    ext x
    exact ⟨fun hx => ⟨hx.1, (hmemN x hx.1).1 hx.2⟩, fun hx => ⟨hx.1, (hmemN x hx.1).2 hx.2⟩⟩
  have hΦc : Continuous Φ := continuousOn_univ.mp hΦ.isPiecewiseAffineOn.continuousOn
  have hgc : Continuous g := continuousOn_univ.mp hg.continuousOn
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [hA' x hx.1 hx.2]
    change g (pA x) = a' ((pA x).1 + β (pA x).2, γ (pA x).2)
    exact (ha'eq (pA x).1 (pA x).2).symm
  · have hbox : IsPolyhedron (Icc (-r') r' ×ˢ Icc tlo' r') :=
      (isHPolytope_Icc.prod isHPolytope_Icc).isPolyhedron
    have hP1 : IsPolyhedron (univ ∩ Φ ⁻¹' (Icc (-r') r' ×ˢ Icc tlo' r')) :=
      hΦ.isPolyhedron_preimage hbox (subset_univ _)
    have hP2 := (hg.mono_of_isPolyhedron hP1 (subset_univ _)).isPolyhedron_sublevel hP1 r'
    have hgneg : IsPiecewiseAffineOn (fun q => -g q) univ :=
      (hg.affine_comp (-AffineMap.id ℝ ℝ)).congr fun _ _ => rfl
    have hP3 := (hgneg.mono_of_isPolyhedron hP2 (subset_univ _)).isPolyhedron_sublevel hP2 r'
    have hPpoly : IsPolyhedron P := by
      convert hP3 using 1
      ext q
      simp only [hPdef, blockBox, mem_ofPred_eq, mem_inter_iff, mem_univ, true_and,
        mem_preimage, mem_prod, mem_Icc, abs_le]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
        exact ⟨⟨⟨⟨h3, h4⟩, h5, h6⟩, h2⟩, by linarith⟩
      · rintro ⟨⟨⟨⟨h3, h4⟩, h5, h6⟩, h2⟩, h1⟩
        exact ⟨⟨by linarith, h2⟩, ⟨h3, h4⟩, h5, h6⟩
    have h2 := (hpl.inter_preimage_of_isPolyhedron hPpoly).comp_of_univ hΦ
    rw [← hSA'] at h2
    rw [himage]
    exact h2.congr fun x hx => hproj' x hx.1 hx.2
  · intro x hx hxin
    obtain ⟨hSnhds, U, hU, hUsub⟩ := hgood x hx.1 hxin
    have hin : (g (pA x), Φ (pA x)) ∈ blockBox (r' / 2) (tlo' / 2) := by
      have h := hxin.2
      rw [mem_preimage, mem_preimage, hA' x hx.1 hx.2] at h
      exact h
    have hin1 : |g (pA x)| ≤ r' / 2 := hin.1
    have hin2 : |(Φ (pA x)).1| ≤ r' / 2 := hin.2.1
    have hin3 : tlo' / 2 ≤ (Φ (pA x)).2 := hin.2.2.1
    have hin4 : (Φ (pA x)).2 ≤ r' / 2 := hin.2.2.2
    let W : Set (ℝ × ℝ × ℝ) :=
      {w | |w.1| < r' ∧ |w.2.1| < r' ∧ w.2.2 < r' ∧ tlo' / 2 - r' / 2 < w.2.2}
    have hWo : IsOpen W :=
      (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
        ((isOpen_lt (continuous_abs.comp continuous_snd.fst) continuous_const).inter
          ((isOpen_lt continuous_snd.snd continuous_const).inter
            (isOpen_lt continuous_const continuous_snd.snd)))
    have hGc : Continuous fun q : ℝ × ℝ => (g q, Φ q) := hgc.prodMk hΦc
    let O : Set (ℝ × ℝ) := (fun q : ℝ × ℝ => (g q, Φ q)) ⁻¹' W
    have hOo : IsOpen O := hWo.preimage hGc
    have hpO : pA x ∈ O := by
      change |g (pA x)| < r' ∧ |(Φ (pA x)).1| < r' ∧ (Φ (pA x)).2 < r' ∧
        tlo' / 2 - r' / 2 < (Φ (pA x)).2
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hOP : ∀ q ∈ O, q ∈ Φ ⁻¹' blockHalfPlane tlo' → q ∈ P := by
      intro q hqO hqH
      have h1 : |g q| < r' := hqO.1
      have h2 : |(Φ q).1| < r' := hqO.2.1
      have h3 : (Φ q).2 < r' := hqO.2.2.1
      have h4 : tlo' / 2 - r' / 2 < (Φ q).2 := hqO.2.2.2
      have h5 : tlo' = 0 → 0 ≤ (Φ q).2 := hqH
      change |g q| ≤ r' ∧ |(Φ q).1| ≤ r' ∧ tlo' ≤ (Φ q).2 ∧ (Φ q).2 ≤ r'
      refine ⟨h1.le, h2.le, ?_, h3.le⟩
      rcases htlo' with ht | ht
      · rw [ht] at h4 ⊢
        linarith
      · rw [ht]
        exact h5 ht
    have hSAH : ∀ x' ∈ SA, pA x' ∈ Φ ⁻¹' blockHalfPlane tlo' := by
      intro x' hx' ht0
      obtain ⟨htlo, hγ⟩ := hlow ht0
      have hb := (hpre x' hx').2
      rw [mem_preimage, mem_preimage] at hb
      have ht : 0 ≤ (A (ec (f x'))).2.2 := htlo ▸ hb.2.2.1
      exact (hγ _).2 ht
    refine ⟨?_, ?_⟩
    · have hpc : ContinuousWithinAt pA SA x := hpl.isPiecewiseAffineOn.continuousOn x hx.1
      have h1 : pA ⁻¹' O ∈ 𝓝[SA] x := hpc.preimage_mem_nhdsWithin (hOo.mem_nhds hpO)
      have h2 : pA ⁻¹' O ∈ 𝓝[S] x := nhdsWithin_le_of_mem hSnhds h1
      filter_upwards [hSnhds, h2] with x' hx'SA hx'O
      exact ⟨hx'SA, (hmemN x' hx'SA).2 (hOP _ hx'O (hSAH x' hx'SA))⟩
    · have hsub2 : (U ∩ O) ∩ Φ ⁻¹' blockHalfPlane tlo' ⊆ pA '' (SA ∩ f ⁻¹' N) := by
        rintro q ⟨⟨hqU, hqO⟩, hqH⟩
        obtain ⟨x', hx', rfl⟩ := hUsub ⟨hqU, hqH⟩
        exact ⟨x', ⟨hx', (hmemN x' hx').2 (hOP _ hqO hqH)⟩, rfl⟩
      rw [himage, hproj' x hx.1 hx.2]
      have hV : Φ '' (U ∩ O) ∈ 𝓝 (Φ (pA x)) :=
        hΦ.image_mem_nhds_of_univ (Filter.inter_mem hU (hOo.mem_nhds hpO))
      refine Filter.mem_of_superset (inter_mem_nhdsWithin (blockHalfPlane tlo') hV) ?_
      rintro z ⟨hzH, q, hq, rfl⟩
      exact ⟨q, hsub2 ⟨hq, hzH⟩, rfl⟩

theorem IsStableCrossingBlock.transfer {f : EuclideanSpace ℝ (Fin 2) → M}
    {S SA SB : Set (EuclideanSpace ℝ (Fin 2))}
    {ec ec' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ ℓ' : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM : Set M}
    {A A' : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo r' tlo' : ℝ}
    {a b a' b' : ℝ × ℝ → ℝ} {La Lb η : ℝ} {α β γ : ℝ → ℝ}
    (h : IsStableCrossingBlock f S ec ℓ BdM A r tlo SA SB a b La Lb η)
    (hγ : Function.Surjective γ)
    (hΦA : IsPLHomeomorphOn (fun q : ℝ × ℝ => (q.1 + β q.2, γ q.2)) univ univ)
    (hΦB : IsPLHomeomorphOn (fun q : ℝ × ℝ => (q.1 + α q.2, γ q.2)) univ univ)
    (hgA : IsPiecewiseAffineOn (fun q : ℝ × ℝ => a q + α q.2) univ)
    (hgB : IsPiecewiseAffineOn (fun q : ℝ × ℝ => b q + β q.2) univ)
    (ha'eq : ∀ v t, a' (v + β t, γ t) = a (v, t) + α t)
    (hb'eq : ∀ u t, b' (u + α t, γ t) = b (u, t) + β t)
    (ha' : IsPiecewiseAffineOn a' univ) (hb' : IsPiecewiseAffineOn b' univ)
    (hr' : 0 < r') (hcpt : IsCompact (closure (chartBlock ec' A' r' tlo')))
    (hsrc : closure (chartBlock ec' A' r' tlo') ⊆ ec'.source)
    (hside : (tlo' = -r' ∧ Disjoint (chartBlock ec' A' r' tlo') BdM) ∨
      (tlo' = 0 ∧ tlo = 0 ∧ (∀ t, 0 ≤ γ t ↔ 0 ≤ t) ∧ (∀ t, γ t = 0 ↔ t = 0) ∧
        ∀ z, (A' z).2.2 = ℓ' z))
    (hsub : chartBlock ec' A' r' tlo' ⊆ chartBlock ec A r tlo)
    (hrel : ∀ z ∈ chartBlock ec A r tlo, z ∈ chartBlock ec' A' r' tlo' ↔
      ((A (ec z)).1 + α (A (ec z)).2.2, (A (ec z)).2.1 + β (A (ec z)).2.2,
        γ (A (ec z)).2.2) ∈ blockBox r' tlo')
    (heq : ∀ z ∈ chartBlock ec' A' r' tlo', A' (ec' z) =
      ((A (ec z)).1 + α (A (ec z)).2.2, (A (ec z)).2.1 + β (A (ec z)).2.2, γ (A (ec z)).2.2))
    (hgoodA : ∀ x ∈ SA, f x ∈ innerChartBlock ec' A' r' tlo' → SA ∈ 𝓝[S] x ∧
      ∃ U ∈ 𝓝 (blockSheetProjA ec A f x), U ∩ (fun q : ℝ × ℝ => (q.1 + β q.2, γ q.2)) ⁻¹'
        blockHalfPlane tlo' ⊆ blockSheetProjA ec A f '' SA)
    (hgoodB : ∀ x ∈ SB, f x ∈ innerChartBlock ec' A' r' tlo' → SB ∈ 𝓝[S] x ∧
      ∃ U ∈ 𝓝 (blockSheetProjB ec A f x), U ∩ (fun q : ℝ × ℝ => (q.1 + α q.2, γ q.2)) ⁻¹'
        blockHalfPlane tlo' ⊆ blockSheetProjB ec A f '' SB) :
    IsStableCrossingBlock f S ec' ℓ' BdM A' r' tlo' (SA ∩ f ⁻¹' chartBlock ec' A' r' tlo')
      (SB ∩ f ⁻¹' chartBlock ec' A' r' tlo') a' b' La Lb η := by
  obtain ⟨hr, hη, hLa, hLb, hmar, -, -, hside0, hpre, hdisj, hgrA, hgrB, hplA, hplB, -, -,
    hLipa, hLipb, -, -⟩ := h
  have htlo' : tlo' = -r' ∨ tlo' = 0 := by
    rcases hside with ⟨ht, -⟩ | ⟨ht, -⟩
    · exact Or.inl ht
    · exact Or.inr ht
  have hlow : tlo' = 0 → tlo = 0 ∧ ∀ t, 0 ≤ γ t ↔ 0 ≤ t := by
    intro ht0
    rcases hside with ⟨ht, -⟩ | ⟨-, htlo, hγ0, -⟩
    · exfalso
      linarith
    · exact ⟨htlo, hγ0⟩
  have hpreS : ∀ x ∈ SA ∪ SB, x ∈ S ∧ f x ∈ chartBlock ec A r tlo := by
    intro x hx
    rw [← hpre] at hx
    exact hx
  obtain ⟨hgrA', hplA', hnA'⟩ := blockSheetProjA_transfer (fun x hx => (hpreS x (Or.inl hx)).2)
    hgrA hplA hΦA hgA ha'eq hr' htlo' hlow hrel heq hgoodA
  obtain ⟨hgrB', hplB', hnB'⟩ := blockSheetProjA_transfer (A := A.trans blockSwap)
    (A' := A'.trans blockSwap) (a := b) (a' := b') (α := β) (β := α) (S := S)
    (fun x hx => by rw [chartBlock_trans_blockSwap]; exact (hpreS x (Or.inr hx)).2)
    hgrB (by rw [blockSheetProjA_trans_blockSwap]; exact hplB) hΦB hgB hb'eq hr' htlo' hlow
    (fun z hz => by
      rw [chartBlock_trans_blockSwap] at hz ⊢
      exact (hrel z hz).trans blockSwap_mem_blockBox_iff.symm)
    (fun z hz => by
      rw [chartBlock_trans_blockSwap] at hz
      exact congrArg blockSwap (heq z hz))
    (fun x hx hxin => hgoodB x hx (by rwa [innerChartBlock_trans_blockSwap] at hxin))
  rw [chartBlock_trans_blockSwap, innerChartBlock_trans_blockSwap,
    blockSheetProjA_trans_blockSwap] at hnB'
  rw [chartBlock_trans_blockSwap, blockSheetProjA_trans_blockSwap] at hplB'
  rw [chartBlock_trans_blockSwap] at hgrB'
  refine ⟨hr', hη, hLa, hLb, hmar, hcpt, hsrc, ?_, ?_, ?_, hgrA', fun x hx => hgrB' x hx, hplA',
    hplB', hnA', hnB', ?_, ?_, ha', hb'⟩
  · rcases hside with ⟨ht, hd⟩ | ⟨ht, htlo, -, hγ00, hheight⟩
    · exact Or.inl ⟨ht, hd⟩
    · refine Or.inr ⟨ht, hheight, fun x hx => ?_⟩
      rcases hside0 with ⟨htl, -⟩ | ⟨-, -, hfr⟩
      · exfalso
        linarith
      have hx₀ : x ∈ SA ∪ SB := hx.imp (fun h => h.1) (fun h => h.1)
      have hxN : f x ∈ chartBlock ec' A' r' tlo' := hx.elim (fun h => h.2) (fun h => h.2)
      rw [hfr x hx₀, heq (f x) hxN]
      exact (hγ00 _).symm
  · ext x
    constructor
    · rintro ⟨hxS, hxN⟩
      have hx : x ∈ SA ∪ SB := by
        rw [← hpre]
        exact ⟨hxS, hsub hxN⟩
      rcases hx with hx | hx
      · exact Or.inl ⟨hx, hxN⟩
      · exact Or.inr ⟨hx, hxN⟩
    · rintro (⟨hx, hxN⟩ | ⟨hx, hxN⟩)
      · exact ⟨(hpreS x (Or.inl hx)).1, hxN⟩
      · exact ⟨(hpreS x (Or.inr hx)).1, hxN⟩
  · exact (hdisj.mono_left inter_subset_left).mono_right inter_subset_left
  · intro v v' t
    obtain ⟨s, rfl⟩ := hγ t
    have h1 := ha'eq (v - β s) s
    have h2 := ha'eq (v' - β s) s
    rw [sub_add_cancel] at h1 h2
    rw [h1, h2, add_sub_add_right_eq_sub]
    have h3 := hLipa (v - β s) (v' - β s) s
    rwa [sub_sub_sub_cancel_right] at h3
  · intro u u' t
    obtain ⟨s, rfl⟩ := hγ t
    have h1 := hb'eq (u - α s) s
    have h2 := hb'eq (u' - α s) s
    rw [sub_add_cancel] at h1 h2
    rw [h1, h2, add_sub_add_right_eq_sub]
    have h3 := hLipb (u - α s) (u' - α s) s
    rwa [sub_sub_sub_cancel_right] at h3

end Ambient

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/StableCrossingBlockTransfer.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/KinkedBlockCoordinates.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

def kinkOffset (c₀ c₁ t₀ t : ℝ) : ℝ :=
  c₀ + c₁ * max (t - t₀) 0

def kinkHeight (t₀ κ t : ℝ) : ℝ :=
  (t - t₀) + κ * max (t - t₀) 0

noncomputable def kinkHeightInv (t₀ κ s : ℝ) : ℝ :=
  t₀ + s - κ / (1 + κ) * max s 0

noncomputable def kinkBound (α₁ β₁ κ : ℝ) : ℝ :=
  1 + (1 + |α₁| + |β₁|) * (1 + 1 / (1 + κ))

section Kink

variable {t₀ κ : ℝ}

theorem max_kinkHeight (hκ : -1 < κ) (t : ℝ) :
    max (kinkHeight t₀ κ t) 0 = (1 + κ) * max (t - t₀) 0 := by
  unfold kinkHeight
  rcases le_total 0 (t - t₀) with h | h
  · rw [max_eq_left h, max_eq_left (by nlinarith)]
    ring
  · rw [max_eq_right h, max_eq_right (by linarith)]
    ring

theorem max_kinkHeightInv_sub (hκ : -1 < κ) (s : ℝ) :
    max (kinkHeightInv t₀ κ s - t₀) 0 = max s 0 / (1 + κ) := by
  have h1 : 0 < 1 + κ := by linarith
  have h1' : 1 + κ ≠ 0 := h1.ne'
  unfold kinkHeightInv
  rcases le_total 0 s with h | h
  · have heq : t₀ + s - κ / (1 + κ) * max s 0 - t₀ = s / (1 + κ) := by
      rw [max_eq_left h]
      field_simp
      ring
    rw [heq, max_eq_left h, max_eq_left (div_nonneg h h1.le)]
  · have heq : t₀ + s - κ / (1 + κ) * max s 0 - t₀ = s := by
      rw [max_eq_right h]
      ring
    rw [heq, max_eq_right h, zero_div]

theorem kinkHeight_kinkHeightInv (hκ : -1 < κ) (s : ℝ) :
    kinkHeight t₀ κ (kinkHeightInv t₀ κ s) = s := by
  have hm := max_kinkHeightInv_sub (t₀ := t₀) hκ s
  unfold kinkHeight
  rw [hm]
  unfold kinkHeightInv
  ring

theorem kinkHeightInv_kinkHeight (hκ : -1 < κ) (t : ℝ) :
    kinkHeightInv t₀ κ (kinkHeight t₀ κ t) = t := by
  have h1 : 0 < 1 + κ := by linarith
  have h1' : 1 + κ ≠ 0 := h1.ne'
  unfold kinkHeightInv
  rw [max_kinkHeight hκ t]
  unfold kinkHeight
  field_simp
  ring

theorem kinkHeight_surjective (hκ : -1 < κ) : Function.Surjective (kinkHeight t₀ κ) :=
  fun s => ⟨kinkHeightInv t₀ κ s, kinkHeight_kinkHeightInv hκ s⟩

theorem kinkHeight_nonneg_iff (hκ : -1 < κ) (t : ℝ) : 0 ≤ kinkHeight 0 κ t ↔ 0 ≤ t := by
  unfold kinkHeight
  rw [sub_zero]
  rcases le_total 0 t with h | h
  · rw [max_eq_left h]
    exact ⟨fun _ => h, fun _ => by nlinarith⟩
  · rw [max_eq_right h, mul_zero, add_zero]

theorem kinkHeight_eq_zero_iff (hκ : -1 < κ) (t : ℝ) : kinkHeight 0 κ t = 0 ↔ t = 0 := by
  unfold kinkHeight
  rw [sub_zero]
  rcases le_total 0 t with h | h
  · rw [max_eq_left h]
    constructor
    · intro h0
      have : (1 + κ) * t = 0 := by linarith
      rcases mul_eq_zero.mp this with h2 | h2
      · linarith
      · exact h2
    · intro h0
      rw [h0]
      ring
  · rw [max_eq_right h, mul_zero, add_zero]

theorem kinkHeight_self (t₀ κ : ℝ) : kinkHeight t₀ κ t₀ = 0 := by
  simp [kinkHeight]

theorem kinkOffset_self (c₀ c₁ t₀ : ℝ) : kinkOffset c₀ c₁ t₀ t₀ = c₀ := by
  simp [kinkOffset]

end Kink

theorem isPiecewiseAffineOn_add_mul_max {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L₁ L₂ : E →ᵃ[ℝ] ℝ) (c : ℝ) :
    IsPiecewiseAffineOn (fun x => L₁ x + c * max (L₂ x) 0) univ := by
  have h2 : IsPiecewiseAffineOn (fun x => max (L₂ x) ((AffineMap.const ℝ E (0 : ℝ)) x)) univ :=
    (isPiecewiseAffineOn_of_affine L₂ isOpen_univ).max
      (isPiecewiseAffineOn_of_affine _ isOpen_univ)
  have h3 := (isPiecewiseAffineOn_of_affine L₁ isOpen_univ).add
    (h2.affine_comp (LinearMap.lsmul ℝ ℝ c).toAffineMap)
  refine h3.congr fun x _ => ?_
  simp [smul_eq_mul]

theorem isPLHomeomorphOn_kinkShear (c₀ c₁ t₀ : ℝ) {κ : ℝ} (hκ : -1 < κ) :
    IsPLHomeomorphOn (fun q : ℝ × ℝ => (q.1 + kinkOffset c₀ c₁ t₀ q.2, kinkHeight t₀ κ q.2))
      univ univ := by
  have h1 : 0 < 1 + κ := by linarith
  have h1' : 1 + κ ≠ 0 := h1.ne'
  set Φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 + kinkOffset c₀ c₁ t₀ q.2, kinkHeight t₀ κ q.2)
  let ψ : ℝ × ℝ → ℝ × ℝ := fun q =>
    (q.1 - c₀ - c₁ / (1 + κ) * max q.2 0, kinkHeightInv t₀ κ q.2)
  have hΦψ : ∀ q, Φ (ψ q) = q := by
    intro q
    refine Prod.ext ?_ (kinkHeight_kinkHeightInv hκ q.2)
    change q.1 - c₀ - c₁ / (1 + κ) * max q.2 0 +
      (c₀ + c₁ * max (kinkHeightInv t₀ κ q.2 - t₀) 0) = q.1
    rw [max_kinkHeightInv_sub hκ]
    ring
  have hψΦ : ∀ q, ψ (Φ q) = q := by
    intro q
    refine Prod.ext ?_ (kinkHeightInv_kinkHeight hκ q.2)
    change q.1 + (c₀ + c₁ * max (q.2 - t₀) 0) - c₀ -
      c₁ / (1 + κ) * max (kinkHeight t₀ κ q.2) 0 = q.1
    rw [max_kinkHeight hκ]
    field_simp
    ring
  have hbij : BijOn Φ univ univ :=
    ⟨mapsTo_univ _ _, (Function.LeftInverse.injective hψΦ).injOn,
      fun q _ => ⟨ψ q, mem_univ _, hΦψ q⟩⟩
  have hΦpl : IsPiecewiseAffineOn Φ univ := by
    have ha := isPiecewiseAffineOn_add_mul_max
      ((LinearMap.fst ℝ ℝ ℝ).toAffineMap + AffineMap.const ℝ (ℝ × ℝ) c₀)
      ((LinearMap.snd ℝ ℝ ℝ).toAffineMap - AffineMap.const ℝ (ℝ × ℝ) t₀) c₁
    have hb := isPiecewiseAffineOn_add_mul_max
      ((LinearMap.snd ℝ ℝ ℝ).toAffineMap - AffineMap.const ℝ (ℝ × ℝ) t₀)
      ((LinearMap.snd ℝ ℝ ℝ).toAffineMap - AffineMap.const ℝ (ℝ × ℝ) t₀) κ
    refine (ha.prod_mk hb).congr fun q _ => Prod.ext ?_ ?_ <;> simp [Φ, kinkOffset, kinkHeight]
    ring
  have hψpl : IsPiecewiseAffineOn ψ univ := by
    have ha := isPiecewiseAffineOn_add_mul_max
      ((LinearMap.fst ℝ ℝ ℝ).toAffineMap - AffineMap.const ℝ (ℝ × ℝ) c₀)
      (LinearMap.snd ℝ ℝ ℝ).toAffineMap (-(c₁ / (1 + κ)))
    have hb := isPiecewiseAffineOn_add_mul_max
      ((LinearMap.snd ℝ ℝ ℝ).toAffineMap + AffineMap.const ℝ (ℝ × ℝ) t₀)
      (LinearMap.snd ℝ ℝ ℝ).toAffineMap (-(κ / (1 + κ)))
    refine (ha.prod_mk hb).congr fun q _ => Prod.ext ?_ ?_ <;>
      simp [ψ, kinkHeightInv] <;> ring
  refine ⟨hbij, hΦpl, hψpl.congr fun q _ => ?_⟩
  have h := hbij.invOn_invFunOn.2 (mem_univ q)
  refine (Function.LeftInverse.injective hψΦ) ?_
  rw [h, hΦψ]

theorem isPiecewiseAffineOn_add_kinkOffset {a : ℝ × ℝ → ℝ} (ha : IsPiecewiseAffineOn a univ)
    (c₀ c₁ t₀ : ℝ) :
    IsPiecewiseAffineOn (fun q : ℝ × ℝ => a q + kinkOffset c₀ c₁ t₀ q.2) univ := by
  have hk := isPiecewiseAffineOn_add_mul_max (AffineMap.const ℝ (ℝ × ℝ) c₀)
    ((LinearMap.snd ℝ ℝ ℝ).toAffineMap - AffineMap.const ℝ (ℝ × ℝ) t₀) c₁
  refine (ha.add hk).congr fun q _ => ?_
  simp [kinkOffset]

theorem exists_kinkGraph {a : ℝ × ℝ → ℝ} (ha : IsPiecewiseAffineOn a univ)
    (α₀ α₁ β₀ β₁ t₀ : ℝ) {κ : ℝ} (hκ : -1 < κ) :
    ∃ a' : ℝ × ℝ → ℝ, IsPiecewiseAffineOn a' univ ∧
      ∀ v t, a' (v + kinkOffset β₀ β₁ t₀ t, kinkHeight t₀ κ t) =
        a (v, t) + kinkOffset α₀ α₁ t₀ t := by
  have hΦ := isPLHomeomorphOn_kinkShear β₀ β₁ t₀ hκ
  set Φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 + kinkOffset β₀ β₁ t₀ q.2, kinkHeight t₀ κ q.2)
  set ψ := Function.invFunOn Φ univ
  have hg := isPiecewiseAffineOn_add_kinkOffset ha α₀ α₁ t₀
  have hc := hg.comp hΦ.isPiecewiseAffineOn_invFunOn
  rw [preimage_univ, inter_univ] at hc
  refine ⟨_, hc, fun v t => ?_⟩
  have hψ : ψ (Φ (v, t)) = (v, t) := hΦ.bijOn.invOn_invFunOn.1 (mem_univ _)
  change a (ψ (Φ (v, t))) + kinkOffset α₀ α₁ t₀ (ψ (Φ (v, t))).2 = _
  rw [hψ]

theorem dist_le_kinkBound_mul {α₁ β₁ κ r' tlo' : ℝ} (hκ : -1 < κ) (htlo' : -r' ≤ tlo')
    {w w₀ : ℝ × ℝ × ℝ}
    (hw : (w.1 + kinkOffset (-w₀.1) α₁ w₀.2.2 w.2.2, w.2.1 + kinkOffset (-w₀.2.1) β₁ w₀.2.2 w.2.2,
      kinkHeight w₀.2.2 κ w.2.2) ∈ blockBox r' tlo') :
    dist w w₀ ≤ kinkBound α₁ β₁ κ * r' := by
  have h1 : 0 < 1 + κ := by linarith
  have hu : |w.1 + kinkOffset (-w₀.1) α₁ w₀.2.2 w.2.2| ≤ r' := hw.1
  have hv : |w.2.1 + kinkOffset (-w₀.2.1) β₁ w₀.2.2 w.2.2| ≤ r' := hw.2.1
  have htlo : tlo' ≤ kinkHeight w₀.2.2 κ w.2.2 := hw.2.2.1
  have htr : kinkHeight w₀.2.2 κ w.2.2 ≤ r' := hw.2.2.2
  rw [abs_le] at hu hv
  set s := w.2.2 - w₀.2.2 with hs
  set m := max s 0 with hm
  have hm0 : 0 ≤ m := le_max_right _ _
  have hr' : 0 ≤ r' := by
    have := hu.1.trans hu.2
    linarith
  have hK1 : 0 ≤ 1 + 1 / (1 + κ) := by positivity
  have hsabs : |s| ≤ r' * (1 + 1 / (1 + κ)) := by
    have hk : kinkHeight w₀.2.2 κ w.2.2 = s + κ * m := rfl
    rw [hk] at htlo htr
    rcases le_total 0 s with h | h
    · have hme : m = s := max_eq_left h
      rw [hme] at htr
      have hs1 : s ≤ r' / (1 + κ) := by
        rw [le_div_iff₀ h1]
        linarith
      rw [abs_of_nonneg h]
      have : r' / (1 + κ) = r' * (1 / (1 + κ)) := by ring
      nlinarith
    · have hme : m = 0 := max_eq_right h
      rw [hme, mul_zero, add_zero] at htlo
      rw [abs_of_nonpos h]
      have : 0 ≤ r' * (1 / (1 + κ)) := by positivity
      nlinarith
  have hmle : m ≤ |s| := max_le (le_abs_self s) (abs_nonneg s)
  have hu' : |w.1 - w₀.1| ≤ r' + |α₁| * m := by
    have e : w.1 + kinkOffset (-w₀.1) α₁ w₀.2.2 w.2.2 = (w.1 - w₀.1) + α₁ * m := by
      simp only [kinkOffset, hm, hs]
      ring
    rw [e] at hu
    rw [abs_le]
    have := neg_abs_le α₁
    have := le_abs_self α₁
    constructor <;> nlinarith [abs_nonneg α₁]
  have hv' : |w.2.1 - w₀.2.1| ≤ r' + |β₁| * m := by
    have e : w.2.1 + kinkOffset (-w₀.2.1) β₁ w₀.2.2 w.2.2 = (w.2.1 - w₀.2.1) + β₁ * m := by
      simp only [kinkOffset, hm, hs]
      ring
    rw [e] at hv
    rw [abs_le]
    have := neg_abs_le β₁
    have := le_abs_self β₁
    constructor <;> nlinarith [abs_nonneg β₁]
  have hK : kinkBound α₁ β₁ κ * r' =
      r' + (1 + |α₁| + |β₁|) * (r' * (1 + 1 / (1 + κ))) := by
    unfold kinkBound
    ring
  have hsabs' : |w.2.2 - w₀.2.2| ≤ r' * (1 + 1 / (1 + κ)) := hsabs
  have hmle' : m ≤ r' * (1 + 1 / (1 + κ)) := hmle.trans hsabs
  rw [hK, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  have hA := abs_nonneg α₁
  have hB := abs_nonneg β₁
  have hX : 0 ≤ r' * (1 + 1 / (1 + κ)) := mul_nonneg hr' hK1
  have hαm : |α₁| * m ≤ |α₁| * (r' * (1 + 1 / (1 + κ))) := mul_le_mul_of_nonneg_left hmle' hA
  have hβm : |β₁| * m ≤ |β₁| * (r' * (1 + 1 / (1 + κ))) := mul_le_mul_of_nonneg_left hmle' hB
  refine max_le ?_ (max_le ?_ ?_)
  · nlinarith
  · nlinarith
  · nlinarith

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/KinkedBlockCoordinates.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/StableCrossingBlockRecentre.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem isCompact_blockBox (r tlo : ℝ) : IsCompact (blockBox r tlo) := by
  have h : blockBox r tlo = Icc (-r) r ×ˢ (Icc (-r) r ×ˢ Icc tlo r) := by
    ext p
    simp only [blockBox, mem_ofPred_eq, mem_prod, mem_Icc, abs_le]
  rw [h]
  exact isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem blockHalfPlane_eq_univ {tlo : ℝ} (h : tlo ≠ 0) : blockHalfPlane tlo = univ :=
  eq_univ_of_forall fun _ h0 => absurd h0 h

theorem exists_pos_forall_mem_nhdsWithin_of_isPLHomeomorphOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E → ℝ × ℝ} {S T : Set E}
    {H : Set (ℝ × ℝ)} (hpl : IsPLHomeomorphOn p T (p '' T)) {x₀ : E} (hx₀ : x₀ ∈ T)
    (hS : T ∈ 𝓝[S] x₀) (hH : p '' T ∈ 𝓝[H] (p x₀)) :
    ∃ ε > 0, ∀ x ∈ T, dist (p x) (p x₀) < ε → T ∈ 𝓝[S] x ∧ p '' T ∈ 𝓝[H] (p x) := by
  obtain ⟨O, hO, hx₀O, hOS⟩ := mem_nhdsWithin.mp hS
  obtain ⟨V, hV, hpV, hVH⟩ := mem_nhdsWithin.mp hH
  have hpx₀ : p x₀ ∈ p '' T := mem_image_of_mem p hx₀
  have hψ₀ : Function.invFunOn p T (p x₀) = x₀ := hpl.bijOn.invOn_invFunOn.1 hx₀
  have hψc : ContinuousWithinAt (Function.invFunOn p T) (p '' T) (p x₀) :=
    hpl.isPiecewiseAffineOn_invFunOn.continuousOn _ hpx₀
  have hpre : Function.invFunOn p T ⁻¹' O ∈ 𝓝[p '' T] (p x₀) :=
    hψc.preimage_mem_nhdsWithin (by rw [hψ₀]; exact hO.mem_nhds hx₀O)
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhdsWithin_iff.mp hpre
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp hV (p x₀) hpV
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun x hx hdist => ⟨?_, ?_⟩⟩
  · have hxO : x ∈ O := by
      have h1 : Function.invFunOn p T (p x) ∈ O :=
        hball₁ ⟨mem_ball.mpr (hdist.trans_le (min_le_left _ _)), mem_image_of_mem p hx⟩
      rwa [hpl.bijOn.invOn_invFunOn.1 hx] at h1
    exact mem_nhdsWithin.mpr ⟨O, hO, hxO, hOS⟩
  · have hxV : p x ∈ V := hball₂ (mem_ball.mpr (hdist.trans_le (min_le_right _ _)))
    exact mem_nhdsWithin.mpr ⟨V, hV, hxV, hVH⟩

section Ambient

variable {M : Type u} [TopologicalSpace M]

theorem IsStableCrossingBlock.exists_kink_recentre [T2Space M]
    {f : EuclideanSpace ℝ (Fin 2) → M} {S SA SB : Set (EuclideanSpace ℝ (Fin 2))}
    {ec ec' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ ℓ' : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM : Set M}
    {A A' : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo : ℝ}
    {a b : ℝ × ℝ → ℝ} {La Lb η α₁ β₁ κ : ℝ} {y : M} {O : Set M}
    (h : IsStableCrossingBlock f S ec ℓ BdM A r tlo SA SB a b La Lb η)
    (hBd : ∀ z ∈ ec.source, z ∈ BdM ↔ ℓ (ec z) = 0)
    (hyd : y ∈ doublePointSet f S) (hy : y ∈ innerChartBlock ec A r tlo)
    (hκ : -1 < κ) (hO : IsOpen O) (hyO : y ∈ O) (hOsrc : O ⊆ ec.source ∩ ec'.source)
    (hOpos : ∀ z ∈ O, tlo = 0 → (A (ec y)).2.2 ≠ 0 → 0 < (A (ec z)).2.2)
    (hA'y : A' (ec' y) = 0)
    (hrel : ∀ z ∈ O, (tlo = 0 → 0 ≤ (A (ec z)).2.2) → A' (ec' z) =
      ((A (ec z)).1 + kinkOffset (-(A (ec y)).1) α₁ (A (ec y)).2.2 (A (ec z)).2.2,
        (A (ec z)).2.1 + kinkOffset (-(A (ec y)).2.1) β₁ (A (ec y)).2.2 (A (ec z)).2.2,
        kinkHeight (A (ec y)).2.2 κ (A (ec z)).2.2))
    (hbd : tlo = 0 → (A (ec y)).2.2 = 0 → (∀ z, (A' z).2.2 = ℓ' z) ∧
      ∀ z ∈ O, (0 ≤ (A (ec z)).2.2 ↔ 0 ≤ (A' (ec' z)).2.2)) :
    ∃ (r' tlo' : ℝ) (a' b' : ℝ × ℝ → ℝ), 0 < r' ∧
      IsStableCrossingBlock f S ec' ℓ' BdM A' r' tlo' (SA ∩ f ⁻¹' chartBlock ec' A' r' tlo')
        (SB ∩ f ⁻¹' chartBlock ec' A' r' tlo') a' b' La Lb η ∧
      chartBlock ec' A' r' tlo' ⊆ O := by
  classical
  obtain ⟨hr, -, -, -, -, -, -, hside0, hpre, -, -, -, hplA, hplB, hnA, hnB, -, -, hpa, hpb⟩ :=
    id h
  set w₀ := A (ec y) with hw₀
  have htlo : tlo = -r ∨ tlo = 0 := hside0.imp (fun h => h.1) (fun h => h.1)
  have htle : tlo ≤ 0 := by
    rcases htlo with h | h
    · linarith
    · exact h.le
  have hyB : y ∈ chartBlock ec A r tlo := chartBlock_mono_of_half ec A hr.le htle hy
  obtain ⟨⟨xA, hxA, hfxA⟩, ⟨xB, hxB, hfxB⟩⟩ := sheets_nonempty_of_isStableCrossingBlock h hyd hyB
  have hfxA' : f xA = y := hfxA
  have hfxB' : f xB = y := hfxB
  have hinA : f xA ∈ innerChartBlock ec A r tlo := by rw [hfxA']; exact hy
  have hinB : f xB ∈ innerChartBlock ec A r tlo := by rw [hfxB']; exact hy
  obtain ⟨εA, hεA, hgoodA⟩ := exists_pos_forall_mem_nhdsWithin_of_isPLHomeomorphOn hplA hxA
    (hnA xA hxA hinA).1 (hnA xA hxA hinA).2
  obtain ⟨εB, hεB, hgoodB⟩ := exists_pos_forall_mem_nhdsWithin_of_isPLHomeomorphOn hplB hxB
    (hnB xB hxB hinB).1 (hnB xB hxB hinB).2
  have hw₀in : w₀ ∈ blockBox (r / 2) (tlo / 2) := hy.2
  have hw₀1 : |w₀.1| ≤ r / 2 := hw₀in.1
  have hw₀2 : |w₀.2.1| ≤ r / 2 := hw₀in.2.1
  have hw₀3 : tlo / 2 ≤ w₀.2.2 := hw₀in.2.2.1
  have hw₀4 : w₀.2.2 ≤ r / 2 := hw₀in.2.2.2
  have hyS : y ∈ ec.source := (hOsrc hyO).1
  set G : Set (ℝ × ℝ × ℝ) := A '' (ec.target ∩ ec.symm ⁻¹' O) with hGdef
  have hGo : IsOpen G := by
    have heq : G = A.symm ⁻¹' (ec.target ∩ ec.symm ⁻¹' O) := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        rwa [mem_preimage, A.symm_apply_apply]
      · intro hw
        exact ⟨A.symm w, hw, A.apply_symm_apply w⟩
    rw [heq]
    exact (ec.isOpen_inter_preimage_symm hO).preimage
      A.symm.toAffineMap.continuous_of_finiteDimensional
  have hw₀G : w₀ ∈ G :=
    ⟨ec y, ⟨ec.map_source hyS, by rw [mem_preimage, ec.left_inv hyS]; exact hyO⟩, rfl⟩
  obtain ⟨ρG, hρG, hballG⟩ := Metric.isOpen_iff.mp hGo w₀ hw₀G
  set ρ₂ := min (min εA εB) (min ρG (r / 2)) with hρ₂
  have hρ₂pos : 0 < ρ₂ := lt_min (lt_min hεA hεB) (lt_min hρG (by linarith))
  have hρA : ρ₂ ≤ εA := (min_le_left _ _).trans (min_le_left _ _)
  have hρB : ρ₂ ≤ εB := (min_le_left _ _).trans (min_le_right _ _)
  have hρG' : ρ₂ ≤ ρG := (min_le_right _ _).trans (min_le_left _ _)
  have hρr : ρ₂ ≤ r / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set K := kinkBound α₁ β₁ κ with hKdef
  have hKpos : 0 < K := by
    have h1 : 0 < 1 + κ := by linarith
    have h2 : 0 ≤ (1 + |α₁| + |β₁|) * (1 + 1 / (1 + κ)) := by positivity
    rw [hKdef, kinkBound]
    linarith
  set V' : Set (EuclideanSpace ℝ (Fin 3)) := ec'.target ∩ ec'.symm ⁻¹' O with hV'def
  have hV'o : IsOpen V' := ec'.isOpen_inter_preimage_symm hO
  have hyS' : y ∈ ec'.source := (hOsrc hyO).2
  have hyV' : ec' y ∈ V' :=
    ⟨ec'.map_source hyS', by rw [mem_preimage, ec'.left_inv hyS']; exact hyO⟩
  have hA'Vo : IsOpen (A' '' V') := by
    have heq : A' '' V' = A'.symm ⁻¹' V' := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        rwa [mem_preimage, A'.symm_apply_apply]
      · intro hw
        exact ⟨A'.symm w, hw, A'.apply_symm_apply w⟩
    rw [heq]
    exact hV'o.preimage A'.symm.toAffineMap.continuous_of_finiteDimensional
  obtain ⟨ρV, hρV, hballV⟩ := Metric.isOpen_iff.mp hA'Vo 0 ⟨ec' y, hyV', hA'y⟩
  set r' := min (ρ₂ / (2 * K)) (ρV / 2) with hr'def
  have hr' : 0 < r' := lt_min (div_pos hρ₂pos (mul_pos two_pos hKpos)) (by linarith)
  have hKr' : K * r' < ρ₂ := by
    have h1 : r' * (2 * K) ≤ ρ₂ := (le_div_iff₀ (mul_pos two_pos hKpos)).mp (min_le_left _ _)
    linarith
  have hr'V : r' < ρV := by
    have h1 : r' ≤ ρV / 2 := min_le_right _ _
    linarith
  set bnd : Prop := tlo = 0 ∧ w₀.2.2 = 0 with hbnd
  set tlo' : ℝ := if bnd then 0 else -r' with htlo'def
  have htlo'lo : -r' ≤ tlo' := by
    rw [htlo'def]
    split_ifs
    · linarith
    · exact le_rfl
  have htlo'le : tlo' ≤ 0 := by
    rw [htlo'def]
    split_ifs
    · exact le_rfl
    · linarith
  have hbox : ∀ q ∈ blockBox r' tlo', q ∈ ball (0 : ℝ × ℝ × ℝ) ρV := by
    intro q hq
    obtain ⟨h1, h2, h3, h4⟩ := hq
    rw [mem_ball, dist_zero_right, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have h5 : |q.2.2| ≤ r' := abs_le.mpr ⟨by linarith, h4⟩
    exact lt_of_le_of_lt (max_le h1 (max_le h2 h5)) hr'V
  have hNO : ∀ z ∈ chartBlock ec' A' r' tlo', z ∈ O := by
    rintro z ⟨hzs, hzb⟩
    obtain ⟨v, hv, hveq⟩ := hballV (hbox _ hzb)
    have hv' : v = ec' z := A'.injective hveq
    rw [hv'] at hv
    have h1 := hv.2
    rwa [mem_preimage, ec'.left_inv hzs] at h1
  have hNeq : chartBlock ec' A' r' tlo' = ec'.symm '' (A'.symm '' blockBox r' tlo') := by
    ext z
    constructor
    · rintro ⟨hzs, hzb⟩
      exact ⟨ec' z, ⟨A' (ec' z), hzb, A'.symm_apply_apply _⟩, ec'.left_inv hzs⟩
    · rintro ⟨x, ⟨q, hq, rfl⟩, rfl⟩
      obtain ⟨v, hv, hveq⟩ := hballV (hbox q hq)
      have hvq : A'.symm q = v := by rw [← hveq, A'.symm_apply_apply]
      have hvt : A'.symm q ∈ ec'.target := hvq ▸ hv.1
      refine ⟨ec'.map_target hvt, ?_⟩
      rw [mem_preimage, mem_preimage, ec'.right_inv hvt, A'.apply_symm_apply]
      exact hq
  have hNcpt : IsCompact (chartBlock ec' A' r' tlo') := by
    rw [hNeq]
    refine ((isCompact_blockBox r' tlo').image A'.symm.toAffineMap.continuous_of_finiteDimensional
      ).image_of_continuousOn (ec'.continuousOn_symm.mono ?_)
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨v, hv, hveq⟩ := hballV (hbox q hq)
    have hvq : A'.symm q = v := by rw [← hveq, A'.symm_apply_apply]
    change A'.symm q ∈ ec'.target
    rw [hvq]
    exact hv.1
  have hNclosure : closure (chartBlock ec' A' r' tlo') = chartBlock ec' A' r' tlo' :=
    hNcpt.isClosed.closure_eq
  have hpremN : ∀ z ∈ chartBlock ec' A' r' tlo', tlo = 0 → 0 ≤ (A (ec z)).2.2 := by
    intro z hz ht0
    by_cases hb : w₀.2.2 = 0
    · have hbnd' : bnd := ⟨ht0, hb⟩
      have htl : tlo' = 0 := by rw [htlo'def, ite_eq_left hbnd']
      have h1 : 0 ≤ (A' (ec' z)).2.2 := by
        have := hz.2.2.2.1
        rwa [htl] at this
      exact ((hbd ht0 hb).2 z (hNO z hz)).2 h1
    · exact (hOpos z (hNO z hz) ht0 hb).le
  set Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun w =>
    (w.1 + kinkOffset (-w₀.1) α₁ w₀.2.2 w.2.2, w.2.1 + kinkOffset (-w₀.2.1) β₁ w₀.2.2 w.2.2,
      kinkHeight w₀.2.2 κ w.2.2) with hΨdef
  have heqN : ∀ z ∈ chartBlock ec' A' r' tlo', A' (ec' z) = Ψ (A (ec z)) :=
    fun z hz => hrel z (hNO z hz) (hpremN z hz)
  have hdistN : ∀ z, Ψ (A (ec z)) ∈ blockBox r' tlo' → dist (A (ec z)) w₀ < ρ₂ :=
    fun z hz => (dist_le_kinkBound_mul (w := A (ec z)) (w₀ := w₀) hκ htlo'lo hz).trans_lt hKr'
  have hsub : chartBlock ec' A' r' tlo' ⊆ chartBlock ec A r tlo := by
    intro z hz
    have hzb : A' (ec' z) ∈ blockBox r' tlo' := hz.2
    rw [heqN z hz] at hzb
    have hd := hdistN z hzb
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq] at hd
    have hd1 : |(A (ec z)).1 - w₀.1| < ρ₂ := (le_max_left _ _).trans_lt hd
    have hd2 : |(A (ec z)).2.1 - w₀.2.1| < ρ₂ :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hd
    have hd3 : |(A (ec z)).2.2 - w₀.2.2| < ρ₂ :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hd
    rw [abs_lt] at hd1 hd2 hd3
    rw [abs_le] at hw₀1 hw₀2
    refine ⟨(hOsrc (hNO z hz)).1, ?_⟩
    change |(A (ec z)).1| ≤ r ∧ |(A (ec z)).2.1| ≤ r ∧ tlo ≤ (A (ec z)).2.2 ∧
      (A (ec z)).2.2 ≤ r
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩, ?_,
      by linarith⟩
    rcases htlo with ht | ht
    · rw [ht]
      rw [ht] at hw₀3
      linarith
    · rw [ht]
      exact hpremN z hz ht
  have hrelN : ∀ z ∈ chartBlock ec A r tlo,
      z ∈ chartBlock ec' A' r' tlo' ↔ Ψ (A (ec z)) ∈ blockBox r' tlo' := by
    intro z hz
    constructor
    · intro hzN
      rw [← heqN z hzN]
      exact hzN.2
    · intro hzb
      have hd := hdistN z hzb
      obtain ⟨x, hx, hxz⟩ := hballG (mem_ball.mpr (hd.trans_le hρG'))
      have hxz' : x = ec z := A.injective hxz
      have hzO : z ∈ O := by
        have h1 := hx.2
        rwa [mem_preimage, hxz', ec.left_inv hz.1] at h1
      have hprem : tlo = 0 → 0 ≤ (A (ec z)).2.2 := by
        intro ht0
        have h1 := hz.2.2.2.1
        rwa [ht0] at h1
      refine ⟨(hOsrc hzO).2, ?_⟩
      change A' (ec' z) ∈ blockBox r' tlo'
      rw [hrel z hzO hprem]
      exact hzb
  obtain ⟨a', ha'pl, ha'eq⟩ := exists_kinkGraph hpa (-w₀.1) α₁ (-w₀.2.1) β₁ w₀.2.2 hκ
  obtain ⟨b', hb'pl, hb'eq⟩ := exists_kinkGraph hpb (-w₀.2.1) β₁ (-w₀.1) α₁ w₀.2.2 hκ
  have hside : (tlo' = -r' ∧ Disjoint (chartBlock ec' A' r' tlo') BdM) ∨
      (tlo' = 0 ∧ tlo = 0 ∧ (∀ t, 0 ≤ kinkHeight w₀.2.2 κ t ↔ 0 ≤ t) ∧
        (∀ t, kinkHeight w₀.2.2 κ t = 0 ↔ t = 0) ∧ ∀ z, (A' z).2.2 = ℓ' z) := by
    by_cases hb : bnd
    · obtain ⟨ht0, hw0⟩ := hb
      right
      refine ⟨by rw [htlo'def, ite_eq_left ⟨ht0, hw0⟩], ht0, ?_, ?_, (hbd ht0 hw0).1⟩
      · rw [hw0]
        exact kinkHeight_nonneg_iff hκ
      · rw [hw0]
        exact kinkHeight_eq_zero_iff hκ
    · left
      refine ⟨by rw [htlo'def, ite_eq_right hb], ?_⟩
      rcases hside0 with ⟨-, hdis⟩ | ⟨ht, hheight, -⟩
      · exact hdis.mono_left hsub
      · rw [Set.disjoint_left]
        intro z hz hzB
        have hw0 : w₀.2.2 ≠ 0 := fun h0 => hb ⟨ht, h0⟩
        have hpos := hOpos z (hNO z hz) ht hw0
        have hzs : z ∈ ec.source := (hOsrc (hNO z hz)).1
        have h1 := (hBd z hzs).1 hzB
        rw [← hheight] at h1
        linarith
  have hdistIn : ∀ x, f x ∈ chartBlock ec' A' r' tlo' → dist (A (ec (f x))) w₀ < ρ₂ := by
    intro x hx
    have h1 : A' (ec' (f x)) ∈ blockBox r' tlo' := hx.2
    rw [heqN _ hx] at h1
    exact hdistN _ h1
  have hinSub : innerChartBlock ec' A' r' tlo' ⊆ chartBlock ec' A' r' tlo' :=
    chartBlock_mono_of_half ec' A' hr'.le htlo'le
  have hUform : ∀ (c₀ c₁ : ℝ) (P : Set (ℝ × ℝ)) (p : ℝ × ℝ) (z : M),
      z ∈ chartBlock ec' A' r' tlo' → p.2 = (A (ec z)).2.2 → P ∈ 𝓝[blockHalfPlane tlo] p →
      ∃ U ∈ 𝓝 p, U ∩ (fun q : ℝ × ℝ => (q.1 + kinkOffset c₀ c₁ w₀.2.2 q.2,
        kinkHeight w₀.2.2 κ q.2)) ⁻¹' blockHalfPlane tlo' ⊆ P := by
    intro c₀ c₁ P p z hz hpz hP
    rcases htlo with ht | ht
    · have hne : tlo ≠ 0 := by
        rw [ht]
        exact (neg_neg_of_pos hr).ne
      rw [blockHalfPlane_eq_univ hne, nhdsWithin_univ] at hP
      exact ⟨P, hP, inter_subset_left⟩
    · obtain ⟨U, hUo, hpU, hUP⟩ := mem_nhdsWithin.mp hP
      by_cases hb : w₀.2.2 = 0
      · refine ⟨U, hUo.mem_nhds hpU, fun q hq => hUP ⟨hq.1, fun _ => ?_⟩⟩
        have htl : tlo' = 0 := by rw [htlo'def, ite_eq_left ⟨ht, hb⟩]
        have h1 : 0 ≤ kinkHeight w₀.2.2 κ q.2 := hq.2 htl
        rw [hb] at h1
        exact (kinkHeight_nonneg_iff hκ q.2).1 h1
      · have hpos : 0 < p.2 := by
          rw [hpz]
          exact hOpos z (hNO z hz) ht hb
        refine ⟨U ∩ {q | 0 < q.2}, Filter.inter_mem (hUo.mem_nhds hpU)
          ((isOpen_lt continuous_const continuous_snd).mem_nhds hpos),
          fun q hq => hUP ⟨hq.1.1, fun _ => hq.1.2.le⟩⟩
  have hpxA : blockSheetProjA ec A f xA = w₀.2 := by
    simp only [blockSheetProjA, hfxA', hw₀, Prod.mk.eta]
  have hpxB : blockSheetProjB ec A f xB = (w₀.1, w₀.2.2) := by
    simp only [blockSheetProjB, hfxB', hw₀]
  have hgA : ∀ x ∈ SA, f x ∈ innerChartBlock ec' A' r' tlo' → SA ∈ 𝓝[S] x ∧
      ∃ U ∈ 𝓝 (blockSheetProjA ec A f x), U ∩ (fun q : ℝ × ℝ =>
        (q.1 + kinkOffset (-w₀.2.1) β₁ w₀.2.2 q.2, kinkHeight w₀.2.2 κ q.2)) ⁻¹'
          blockHalfPlane tlo' ⊆ blockSheetProjA ec A f '' SA := by
    intro x hx hxin
    have hxN := hinSub hxin
    have hd := hdistIn x hxN
    have hdp : dist (blockSheetProjA ec A f x) (blockSheetProjA ec A f xA) < εA := by
      rw [hpxA]
      have h2 : dist (A (ec (f x))).2 w₀.2 ≤ dist (A (ec (f x))) w₀ := by
        rw [Prod.dist_eq]
        exact le_max_right _ _
      exact (h2.trans_lt hd).trans_le hρA
    obtain ⟨hS, hP⟩ := hgoodA x hx hdp
    exact ⟨hS, hUform (-w₀.2.1) β₁ _ _ (f x) hxN rfl hP⟩
  have hgB : ∀ x ∈ SB, f x ∈ innerChartBlock ec' A' r' tlo' → SB ∈ 𝓝[S] x ∧
      ∃ U ∈ 𝓝 (blockSheetProjB ec A f x), U ∩ (fun q : ℝ × ℝ =>
        (q.1 + kinkOffset (-w₀.1) α₁ w₀.2.2 q.2, kinkHeight w₀.2.2 κ q.2)) ⁻¹'
          blockHalfPlane tlo' ⊆ blockSheetProjB ec A f '' SB := by
    intro x hx hxin
    have hxN := hinSub hxin
    have hd := hdistIn x hxN
    have hdp : dist (blockSheetProjB ec A f x) (blockSheetProjB ec A f xB) < εB := by
      rw [hpxB]
      have h2 : dist ((A (ec (f x))).1, (A (ec (f x))).2.2) (w₀.1, w₀.2.2) ≤
          dist (A (ec (f x))) w₀ := by
        rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
        exact max_le_max le_rfl (le_max_right _ _)
      exact (h2.trans_lt hd).trans_le hρB
    obtain ⟨hS, hP⟩ := hgoodB x hx hdp
    exact ⟨hS, hUform (-w₀.1) α₁ _ _ (f x) hxN rfl hP⟩
  have hblock := IsStableCrossingBlock.transfer (α := kinkOffset (-w₀.1) α₁ w₀.2.2)
    (β := kinkOffset (-w₀.2.1) β₁ w₀.2.2) (γ := kinkHeight w₀.2.2 κ) (ℓ' := ℓ') h
    (kinkHeight_surjective hκ) (isPLHomeomorphOn_kinkShear (-w₀.2.1) β₁ w₀.2.2 hκ)
    (isPLHomeomorphOn_kinkShear (-w₀.1) α₁ w₀.2.2 hκ)
    (isPiecewiseAffineOn_add_kinkOffset hpa (-w₀.1) α₁ w₀.2.2)
    (isPiecewiseAffineOn_add_kinkOffset hpb (-w₀.2.1) β₁ w₀.2.2)
    ha'eq hb'eq ha'pl hb'pl hr' (by rw [hNclosure]; exact hNcpt)
    (by rw [hNclosure]; exact fun z hz => hz.1) hside hsub hrelN heqN hgA hgB
  exact ⟨r', tlo', a', b', hr', hblock, hNO⟩

end Ambient

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/StableCrossingBlockRecentre.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SheetBlockAssembly.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem isHPolytope_blockBox (r tlo : ℝ) : IsHPolytope (blockBox r tlo) := by
  have h : blockBox r tlo = Icc (-r) r ×ˢ (Icc (-r) r ×ˢ Icc tlo r) := by
    ext p
    simp only [blockBox, mem_ofPred_eq, mem_prod, mem_Icc, abs_le]
  rw [h]
  exact isHPolytope_Icc.prod (isHPolytope_Icc.prod isHPolytope_Icc)

section Ambient

variable {M : Type u} [TopologicalSpace M]

theorem exists_isOpen_inter_preimage_subset_ball_union [T2Space M]
    {f : EuclideanSpace ℝ (Fin 2) → M} {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsCompact S)
    (hf : ContinuousOn f S) {x₁ x₂ : EuclideanSpace ℝ (Fin 2)} {y : M}
    (hfib : ∀ x ∈ S, f x = y → x = x₁ ∨ x = x₂) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ O : Set M, IsOpen O ∧ y ∈ O ∧ S ∩ f ⁻¹' O ⊆ ball x₁ ρ ∪ ball x₂ ρ := by
  set K : Set (EuclideanSpace ℝ (Fin 2)) := S \ (ball x₁ ρ ∪ ball x₂ ρ) with hK
  have hKc : IsCompact K := hS.diff (isOpen_ball.union isOpen_ball)
  have hfK : IsCompact (f '' K) := hKc.image_of_continuousOn (hf.mono sdiff_subset)
  refine ⟨(f '' K)ᶜ, hfK.isClosed.isOpen_compl, ?_, ?_⟩
  · rintro ⟨x, ⟨hxS, hxb⟩, hxy⟩
    rcases hfib x hxS hxy with rfl | rfl
    · exact hxb (Or.inl (mem_ball_self hρ))
    · exact hxb (Or.inr (mem_ball_self hρ))
  · rintro x ⟨hxS, hxO⟩
    by_contra hxb
    exact hxO ⟨x, ⟨hxS, hxb⟩, rfl⟩

theorem exists_pos_chartBlock_subset_of_isOpen [T2Space M]
    (ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ) {y : M} (hy : y ∈ ec.source)
    (hA : A (ec y) = 0) {O : Set M} (hO : IsOpen O) (hyO : y ∈ O) :
    ∃ r₀ > 0, ∀ r tlo : ℝ, 0 < r → r ≤ r₀ → -r ≤ tlo →
      chartBlock ec A r tlo ⊆ O ∧ IsCompact (closure (chartBlock ec A r tlo)) ∧
        closure (chartBlock ec A r tlo) ⊆ ec.source ∧
          ∀ q ∈ blockBox r tlo, ∃ z ∈ chartBlock ec A r tlo, A (ec z) = q := by
  set O' : Set M := O ∩ ec.source with hO'
  have hO'o : IsOpen (ec '' O') :=
    ec.isOpen_image_of_subset_source (hO.inter ec.open_source) inter_subset_right
  have hAsc : Continuous A.symm := A.symm.toAffineMap.continuous_of_finiteDimensional
  have hW : IsOpen (A.symm ⁻¹' (ec '' O')) := hO'o.preimage hAsc
  have h0 : (0 : ℝ × ℝ × ℝ) ∈ A.symm ⁻¹' (ec '' O') := by
    change A.symm 0 ∈ ec '' O'
    rw [← hA, AffineEquiv.symm_apply_apply]
    exact ⟨y, ⟨hyO, hy⟩, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW 0 h0
  refine ⟨ε / 2, half_pos hε, fun r tlo hr hrε htlo => ?_⟩
  have hbox : ∀ p ∈ blockBox r tlo, A.symm p ∈ ec '' O' := by
    intro p hp
    apply hball
    obtain ⟨h1, h2, h3, h4⟩ := hp
    have h3' : |p.2.2| ≤ r := abs_le.mpr ⟨by linarith, h4⟩
    rw [mem_ball, dist_zero_right]
    have hle : ‖p‖ ≤ r := by
      rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le h1 (max_le h2 h3')
    linarith
  have hsub : chartBlock ec A r tlo ⊆ O := by
    rintro z ⟨hzs, hzb⟩
    obtain ⟨z', ⟨hz'O, hz's⟩, hz'z⟩ := hbox _ hzb
    rw [AffineEquiv.symm_apply_apply] at hz'z
    rw [← ec.injOn hz's hzs hz'z]
    exact hz'O
  have heq : chartBlock ec A r tlo = ec.symm '' (A.symm '' blockBox r tlo) := by
    ext z
    constructor
    · rintro ⟨hzs, hzb⟩
      exact ⟨ec z, ⟨A (ec z), hzb, AffineEquiv.symm_apply_apply A (ec z)⟩, ec.left_inv hzs⟩
    · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩
      obtain ⟨z', ⟨-, hz's⟩, hz'z⟩ := hbox p hp
      have hqt : A.symm p ∈ ec.target := by rw [← hz'z]; exact ec.map_source hz's
      refine ⟨ec.map_target hqt, ?_⟩
      change A (ec (ec.symm (A.symm p))) ∈ blockBox r tlo
      rw [ec.right_inv hqt, AffineEquiv.apply_symm_apply]
      exact hp
  have hKt : A.symm '' blockBox r tlo ⊆ ec.target := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨z', ⟨-, hz's⟩, hz'z⟩ := hbox p hp
    rw [← hz'z]
    exact ec.map_source hz's
  have hcpt : IsCompact (chartBlock ec A r tlo) := by
    rw [heq]
    exact ((isCompact_blockBox r tlo).image hAsc).image_of_continuousOn
      (ec.continuousOn_symm.mono hKt)
  have hpts : ∀ q ∈ blockBox r tlo, ∃ z ∈ chartBlock ec A r tlo, A (ec z) = q := by
    intro q hq
    have hqt : A.symm q ∈ ec.target := hKt ⟨q, hq, rfl⟩
    refine ⟨ec.symm (A.symm q), ?_, ?_⟩
    · rw [heq]
      exact ⟨A.symm q, ⟨q, hq, rfl⟩, rfl⟩
    · rw [ec.right_inv hqt, AffineEquiv.apply_symm_apply]
  rw [hcpt.isClosed.closure_eq]
  exact ⟨hsub, hcpt, fun z hz => hz.1, hpts⟩

theorem isStableCrossingBlock_of_sheets {f : EuclideanSpace ℝ (Fin 2) → M}
    {S : Set (EuclideanSpace ℝ (Fin 2))} {ec : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ} {BdM : Set M}
    {A : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] ℝ × ℝ × ℝ} {r tlo ρ La Lb η : ℝ}
    {a b : ℝ × ℝ → ℝ} {x₁ x₂ : EuclideanSpace ℝ (Fin 2)}
    {H₁ H₂ : Set (EuclideanSpace ℝ (Fin 2))} {O : Set M}
    (hr : 0 < r) (hη : 0 < η) (hLa : 0 ≤ La) (hLb : 0 ≤ Lb) (hLL : La * Lb ≤ 1 - η)
    (hcpt : IsCompact (closure (chartBlock ec A r tlo)))
    (hsrc : closure (chartBlock ec A r tlo) ⊆ ec.source)
    (hcase : (tlo = -r ∧ Disjoint (chartBlock ec A r tlo) BdM) ∨
      (tlo = 0 ∧ (∀ z, (A z).2.2 = ℓ z) ∧
        ∀ x ∈ H₁ ∪ H₂, (x ∈ frontier S ↔ (A (ec (f x))).2.2 = 0)))
    (hhalf : tlo = 0 → ∀ x ∈ S, f x ∈ ec.source → 0 ≤ (A (ec (f x))).2.2)
    (hfc : ContinuousOn f S) (hbox : chartBlock ec A r tlo ⊆ O)
    (hsep : S ∩ f ⁻¹' O ⊆ ball x₁ ρ ∪ ball x₂ ρ) (hballs : Disjoint (ball x₁ ρ) (ball x₂ ρ))
    (hH₁S : H₁ ⊆ S) (hH₂S : H₂ ⊆ S) (hloc₁ : S ∩ ball x₁ ρ ⊆ H₁)
    (hloc₂ : S ∩ ball x₂ ρ ⊆ H₂) (hfar₁ : Disjoint H₁ (ball x₂ ρ))
    (hfar₂ : Disjoint H₂ (ball x₁ ρ)) (hpoly₁ : IsPolyhedron H₁) (hpoly₂ : IsPolyhedron H₂)
    (hsrc₁ : ∀ x ∈ H₁, f x ∈ ec.source) (hsrc₂ : ∀ x ∈ H₂, f x ∈ ec.source)
    (hpl₁ : IsPiecewiseAffineOn (fun x => A (ec (f x))) H₁)
    (hpl₂ : IsPiecewiseAffineOn (fun x => A (ec (f x))) H₂)
    (hgraph₁ : ∀ x ∈ H₁, (A (ec (f x))).1 = a ((A (ec (f x))).2.1, (A (ec (f x))).2.2))
    (hgraph₂ : ∀ x ∈ H₂, (A (ec (f x))).2.1 = b ((A (ec (f x))).1, (A (ec (f x))).2.2))
    (hΦ₁ : ∃ Φ : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ,
      (∀ x ∈ H₁, blockSheetProjA ec A f x = Φ x) ∧
        ∀ x ∈ ball x₁ ρ, (x ∈ S ↔ (tlo = 0 → 0 ≤ (Φ x).2)))
    (hΦ₂ : ∃ Φ : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ,
      (∀ x ∈ H₂, blockSheetProjB ec A f x = Φ x) ∧
        ∀ x ∈ ball x₂ ρ, (x ∈ S ↔ (tlo = 0 → 0 ≤ (Φ x).2)))
    (hLipa : ∀ v v' t : ℝ, |a (v, t) - a (v', t)| ≤ La * |v - v'|)
    (hLipb : ∀ u u' t : ℝ, |b (u, t) - b (u', t)| ≤ Lb * |u - u'|)
    (hpa : IsPiecewiseAffineOn a univ) (hpb : IsPiecewiseAffineOn b univ) :
    IsStableCrossingBlock f S ec ℓ BdM A r tlo (H₁ ∩ f ⁻¹' chartBlock ec A r tlo)
      (H₂ ∩ f ⁻¹' chartBlock ec A r tlo) a b La Lb η := by
  set SA := H₁ ∩ f ⁻¹' chartBlock ec A r tlo with hSA
  set SB := H₂ ∩ f ⁻¹' chartBlock ec A r tlo with hSB
  have hSA1 : SA ⊆ ball x₁ ρ := by
    intro x hx
    rcases hsep ⟨hH₁S hx.1, hbox hx.2⟩ with h | h
    · exact h
    · exact absurd h (Set.disjoint_left.mp hfar₁ hx.1)
  have hSB2 : SB ⊆ ball x₂ ρ := by
    intro x hx
    rcases hsep ⟨hH₂S hx.1, hbox hx.2⟩ with h | h
    · exact absurd h (Set.disjoint_left.mp hfar₂ hx.1)
    · exact h
  have hpre : S ∩ f ⁻¹' chartBlock ec A r tlo = SA ∪ SB := by
    apply Subset.antisymm
    · rintro x ⟨hxS, hxB⟩
      rcases hsep ⟨hxS, hbox hxB⟩ with h | h
      · exact Or.inl ⟨hloc₁ ⟨hxS, h⟩, hxB⟩
      · exact Or.inr ⟨hloc₂ ⟨hxS, h⟩, hxB⟩
    · rintro x (hx | hx)
      · exact ⟨hH₁S hx.1, hx.2⟩
      · exact ⟨hH₂S hx.1, hx.2⟩
  have hdisj : Disjoint SA SB :=
    Set.disjoint_left.mpr fun x hxA hxB => Set.disjoint_left.mp hballs (hSA1 hxA) (hSB2 hxB)
  have hboxH : ∀ {H : Set (EuclideanSpace ℝ (Fin 2))}, (∀ x ∈ H, f x ∈ ec.source) →
      H ∩ f ⁻¹' chartBlock ec A r tlo = H ∩ (fun x => A (ec (f x))) ⁻¹' blockBox r tlo := by
    intro H hsrcH
    ext x
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hsrcH x h.1, h.2⟩⟩
  have hpolyS : ∀ {H : Set (EuclideanSpace ℝ (Fin 2))}, IsPolyhedron H →
      (∀ x ∈ H, f x ∈ ec.source) → IsPiecewiseAffineOn (fun x => A (ec (f x))) H →
      IsPolyhedron (H ∩ f ⁻¹' chartBlock ec A r tlo) := by
    intro H hH hsrcH hplH
    rw [hboxH hsrcH]
    refine isPolyhedron_inter_preimage_of_isCompact hplH (isHPolytope_blockBox r tlo) ?_
    exact hH.isCompact.of_isClosed_subset
      (hplH.continuousOn.preimage_isClosed_of_isClosed hH.isCompact.isClosed
        (isCompact_blockBox r tlo).isClosed) inter_subset_left
  have hnbS : ∀ x ∈ S, f x ∈ innerChartBlock ec A r tlo →
      f ⁻¹' chartBlock ec A r tlo ∈ 𝓝[S] x := by
    intro x hxS hin
    obtain ⟨hxs, h1, h2, h3, h4⟩ := hin
    have hAc : Continuous A := A.toAffineMap.continuous_of_finiteDimensional
    rcases hcase with ⟨ht, -⟩ | ⟨ht, -, -⟩
    · let Oin : Set M := ec.source ∩ ec ⁻¹' (⇑A ⁻¹'
        {p : ℝ × ℝ × ℝ | |p.1| < r ∧ |p.2.1| < r ∧ |p.2.2| < r})
      have hOin : IsOpen Oin := by
        refine ec.continuousOn.isOpen_inter_preimage ec.open_source (IsOpen.preimage hAc ?_)
        exact (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
          ((isOpen_lt (continuous_abs.comp continuous_snd.fst) continuous_const).inter
          (isOpen_lt (continuous_abs.comp continuous_snd.snd) continuous_const))
      have hfx : f x ∈ Oin := by
        refine ⟨hxs, ?_, ?_, ?_⟩
        · linarith
        · linarith
        · rw [ht] at h3
          exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hsub : Oin ⊆ chartBlock ec A r tlo := by
        rintro z ⟨hzs, hz1, hz2, hz3⟩
        refine ⟨hzs, hz1.le, hz2.le, ?_, ?_⟩
        · rw [ht]
          exact (abs_lt.mp hz3).1.le
        · exact (abs_lt.mp hz3).2.le
      exact (hfc x hxS).preimage_mem_nhdsWithin
        (Filter.mem_of_superset (hOin.mem_nhds hfx) hsub)
    · let Oin : Set M := ec.source ∩ ec ⁻¹' (⇑A ⁻¹'
        {p : ℝ × ℝ × ℝ | |p.1| < r ∧ |p.2.1| < r ∧ p.2.2 < r})
      have hOin : IsOpen Oin := by
        refine ec.continuousOn.isOpen_inter_preimage ec.open_source (IsOpen.preimage hAc ?_)
        exact (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
          ((isOpen_lt (continuous_abs.comp continuous_snd.fst) continuous_const).inter
          (isOpen_lt continuous_snd.snd continuous_const))
      have hfx : f x ∈ Oin := by
        refine ⟨hxs, ?_, ?_, ?_⟩
        · linarith
        · linarith
        · linarith
      have hmem : f ⁻¹' Oin ∈ 𝓝[S] x := (hfc x hxS).preimage_mem_nhdsWithin (hOin.mem_nhds hfx)
      filter_upwards [hmem, self_mem_nhdsWithin] with x' hx' hx'S
      obtain ⟨hx's, hu, hv, htr⟩ := hx'
      refine ⟨hx's, hu.le, hv.le, ?_, htr.le⟩
      rw [ht]
      exact hhalf ht x' hx'S hx's
  have hSnbhd : ∀ {H : Set (EuclideanSpace ℝ (Fin 2))} {x₀ : EuclideanSpace ℝ (Fin 2)},
      H ⊆ S → S ∩ ball x₀ ρ ⊆ H → ∀ x ∈ H ∩ f ⁻¹' chartBlock ec A r tlo, x ∈ ball x₀ ρ →
        f x ∈ innerChartBlock ec A r tlo → H ∩ f ⁻¹' chartBlock ec A r tlo ∈ 𝓝[S] x := by
    intro H x₀ hHS hloc x hx hxb hin
    exact Filter.inter_mem (Filter.mem_of_superset (inter_mem_nhdsWithin S
      (isOpen_ball.mem_nhds hxb)) hloc) (hnbS x (hHS hx.1) hin)
  have hhalfimg : ∀ {x₀ : EuclideanSpace ℝ (Fin 2)} {Φ : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ}
      {T : Set (EuclideanSpace ℝ (Fin 2))},
      (∀ x ∈ ball x₀ ρ, (x ∈ S ↔ (tlo = 0 → 0 ≤ (Φ x).2))) → ∀ x ∈ ball x₀ ρ,
        T ∈ 𝓝[S] x → Φ '' T ∈ 𝓝[blockHalfPlane tlo] (Φ x) := by
    intro x₀ Φ T hS x hxb hT
    obtain ⟨U, hU, hxU, hUS⟩ := mem_nhdsWithin.mp hT
    have hU' : IsOpen (U ∩ ball x₀ ρ) := hU.inter isOpen_ball
    have himg : IsOpen (Φ '' (U ∩ ball x₀ ρ)) := Φ.isOpenMap _ hU'
    have hmem : blockHalfPlane tlo ∩ Φ '' (U ∩ ball x₀ ρ) ∈ 𝓝[blockHalfPlane tlo] (Φ x) :=
      inter_mem_nhdsWithin _ (himg.mem_nhds ⟨x, ⟨hxU, hxb⟩, rfl⟩)
    refine Filter.mem_of_superset hmem ?_
    rintro q ⟨hq, ⟨z, ⟨hzU, hzb⟩, rfl⟩⟩
    exact ⟨z, hUS ⟨hzU, (hS z hzb).mpr hq⟩, rfl⟩
  obtain ⟨Φ₁, hΦ₁eq, hΦ₁S⟩ := hΦ₁
  obtain ⟨Φ₂, hΦ₂eq, hΦ₂S⟩ := hΦ₂
  have hplA : IsPLHomeomorphOn (blockSheetProjA ec A f) SA (blockSheetProjA ec A f '' SA) := by
    have hpoly := hpolyS hpoly₁ hsrc₁ hpl₁
    refine isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hpoly ?_ ?_
    · have h := (hpl₁.affine_comp (LinearMap.snd ℝ ℝ (ℝ × ℝ)).toAffineMap).mono_of_isPolyhedron
        hpoly inter_subset_left
      exact h.congr fun _ _ => rfl
    · refine InjOn.bijOn_image fun x hx x' hx' h => Φ₁.injective ?_
      rw [← hΦ₁eq x hx.1, ← hΦ₁eq x' hx'.1]
      exact h
  have hplB : IsPLHomeomorphOn (blockSheetProjB ec A f) SB (blockSheetProjB ec A f '' SB) := by
    have hpoly := hpolyS hpoly₂ hsrc₂ hpl₂
    refine isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hpoly ?_ ?_
    · have h := (hpl₂.affine_comp ((LinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ)))).toAffineMap).mono_of_isPolyhedron
        hpoly inter_subset_left
      exact h.congr fun _ _ => rfl
    · refine InjOn.bijOn_image fun x hx x' hx' h => Φ₂.injective ?_
      rw [← hΦ₂eq x hx.1, ← hΦ₂eq x' hx'.1]
      exact h
  have hnA : ∀ x ∈ SA, f x ∈ innerChartBlock ec A r tlo → SA ∈ 𝓝[S] x ∧
      blockSheetProjA ec A f '' SA ∈ 𝓝[blockHalfPlane tlo] (blockSheetProjA ec A f x) := by
    intro x hx hin
    have hT := hSnbhd hH₁S hloc₁ x hx (hSA1 hx) hin
    refine ⟨hT, ?_⟩
    rw [image_congr (s := SA) fun z hz => hΦ₁eq z hz.1, hΦ₁eq x hx.1]
    exact hhalfimg hΦ₁S x (hSA1 hx) hT
  have hnB : ∀ x ∈ SB, f x ∈ innerChartBlock ec A r tlo → SB ∈ 𝓝[S] x ∧
      blockSheetProjB ec A f '' SB ∈ 𝓝[blockHalfPlane tlo] (blockSheetProjB ec A f x) := by
    intro x hx hin
    have hT := hSnbhd hH₂S hloc₂ x hx (hSB2 hx) hin
    refine ⟨hT, ?_⟩
    rw [image_congr (s := SB) fun z hz => hΦ₂eq z hz.1, hΦ₂eq x hx.1]
    exact hhalfimg hΦ₂S x (hSB2 hx) hT
  refine ⟨hr, hη, hLa, hLb, hLL, hcpt, hsrc, ?_, hpre, hdisj, fun x hx => hgraph₁ x hx.1,
    fun x hx => hgraph₂ x hx.1, hplA, hplB, hnA, hnB, hLipa, hLipb, hpa, hpb⟩
  rcases hcase with h | ⟨ht, hℓ, hfr⟩
  · exact Or.inl h
  · exact Or.inr ⟨ht, hℓ, fun x hx => hfr x (hx.elim (fun h => Or.inl h.1) fun h => Or.inr h.1)⟩

end Ambient

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SheetBlockAssembly.lean ======
