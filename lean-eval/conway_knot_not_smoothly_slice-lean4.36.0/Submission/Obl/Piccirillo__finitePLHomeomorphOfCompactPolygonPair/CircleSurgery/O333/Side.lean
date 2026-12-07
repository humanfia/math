import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.SheetTopology

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.side_convex_im_pos, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Side.lean:26-28, lib 73afa41051ce.
theorem side_convex_im_pos : Convex ℝ {v : ℂ × ℝ | 0 < v.1.im} :=
  convex_halfSpace_gt (f := fun v : ℂ × ℝ => v.1.im)
    ⟨fun x y => by simp, fun c x => by simp⟩ 0

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.side_convex_im_neg, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Side.lean:30-32, lib 73afa41051ce.
theorem side_convex_im_neg : Convex ℝ {v : ℂ × ℝ | v.1.im < 0} :=
  convex_halfSpace_lt (f := fun v : ℂ × ℝ => v.1.im)
    ⟨fun x y => by simp, fun c x => by simp⟩ 0

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.side_convex_snd_zero, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Side.lean:34-36, lib 73afa41051ce.
theorem side_convex_snd_zero : Convex ℝ {v : ℂ × ℝ | v.2 = 0} :=
  convex_hyperplane (f := fun v : ℂ × ℝ => v.2)
    ⟨fun x y => by simp, fun c x => by simp⟩ 0

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.side_sides_iff, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Side.lean:38-54, lib 73afa41051ce.
/-- The sign bookkeeping: if near `z` the positive side lies in `P'`, the negative side in `Q'`
and the curve in neither, the two sets are exactly the two sides. -/
theorem side_sides_iff {X : Type*} {N P' Q' : Set X} {h : X → ℝ} (hPQ : Disjoint P' Q')
    (hcurve : ∀ y ∈ N, h y = 0 → y ∉ P' ∧ y ∉ Q')
    (hpos : ∀ y ∈ N, 0 < h y → y ∈ P') (hneg : ∀ y ∈ N, h y < 0 → y ∈ Q') :
    ∀ y ∈ N, (y ∈ P' ↔ 0 < h y) ∧ (y ∈ Q' ↔ h y < 0) := by
  intro y hy
  rcases lt_trichotomy (h y) 0 with hlt | heq | hgt
  · have hQ := hneg y hy hlt
    exact ⟨⟨fun hP => (disjoint_left.mp hPQ hP hQ).elim, fun h' => (lt_asymm hlt h').elim⟩,
      ⟨fun _ => hlt, fun _ => hQ⟩⟩
  · obtain ⟨hnP, hnQ⟩ := hcurve y hy heq
    exact ⟨⟨fun hP => (hnP hP).elim, fun h' => (h'.ne' heq).elim⟩,
      ⟨fun hQ => (hnQ hQ).elim, fun h' => (h'.ne heq).elim⟩⟩
  · have hP := hpos y hy hgt
    exact ⟨⟨fun _ => hgt, fun _ => hP⟩,
      ⟨fun hQ => (disjoint_left.mp hPQ hP hQ).elim, fun h' => (lt_asymm hgt h').elim⟩⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.side_sign_of_isEmbedding, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Side.lean:56-150, lib 73afa41051ce.
/-- An abstract form of `side_sign`: an open parameter patch `U` is embedded by `g` onto the
open part `T ∩ {t = 0}` of the plane `{t = 0}`, and the curve is `{Im = 0}` on it. -/
theorem side_sign_of_isEmbedding {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U)
    {z : X} (hzU : z ∈ U) (g : X → ℂ × ℝ) {T : Set (ℂ × ℝ)} (hT : IsOpen T)
    (hι : IsEmbedding (U.domRestrict g)) (hrange : range (U.domRestrict g) = T ∩ {v | v.2 = 0})
    {P Q M : Set X} (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : Disjoint P Q) (hM : M ∈ 𝓝 z)
    (hsides : ∀ y ∈ U ∩ M, (g y).1.im ≠ 0 → y ∈ P ∪ Q)
    (hcurve : ∀ y ∈ U ∩ M, (g y).1.im = 0 → y ∉ P ∧ y ∉ Q)
    (hzP : z ∈ closure P) (hzQ : z ∈ closure Q) :
    ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ ∃ N : Set X, IsOpen N ∧ z ∈ N ∧ N ⊆ U ∧
      ∀ y ∈ N, (y ∈ P ↔ 0 < κ * (g y).1.im) ∧ (y ∈ Q ↔ κ * (g y).1.im < 0) := by
  set ι := U.domRestrict g with hι_def
  obtain ⟨M', hM'M, hM'o, hzM'⟩ := mem_nhds_iff.mp hM
  obtain ⟨t, ht, hti⟩ := hι.isInducing.isOpen_iff.mp (hM'o.preimage continuous_subtype_val)
  have hzt : g z ∈ t ∩ T := by
    have h1 : (⟨z, hzU⟩ : U) ∈ ι ⁻¹' t := by rw [hti]; exact hzM'
    have h2 : ι ⟨z, hzU⟩ ∈ range ι := mem_range_self _
    rw [hrange] at h2
    exact ⟨h1, h2.1⟩
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp (ht.inter hT) (g z) hzt
  set B := Metric.ball (g z) r with hB_def
  have hBT : B ⊆ T := fun x hx => (hB hx).2
  have hBt : B ⊆ t := fun x hx => (hB hx).1
  set N : Set X := Subtype.val '' (ι ⁻¹' B) with hN_def
  have hNopen : IsOpen N := hU.isOpenMap_subtype_val _ (Metric.isOpen_ball.preimage hι.continuous)
  have hzN : z ∈ N := ⟨⟨z, hzU⟩, (show g z ∈ Metric.ball (g z) r from Metric.mem_ball_self hr), rfl⟩
  have hNU : N ⊆ U := Subtype.coe_image_subset U _
  have hNM : N ⊆ M := by
    rintro _ ⟨y, hy, rfl⟩
    have : y ∈ ι ⁻¹' t := hBt hy
    rw [hti] at this
    exact hM'M this
  have hmem : ∀ A : Set (ℂ × ℝ), ∀ y, y ∈ Subtype.val '' (ι ⁻¹' (B ∩ A)) ↔ y ∈ N ∧ g y ∈ A := by
    intro A y
    constructor
    · rintro ⟨y', ⟨hb, ha⟩, rfl⟩
      exact ⟨⟨y', hb, rfl⟩, ha⟩
    · rintro ⟨⟨y', hb, rfl⟩, ha⟩
      exact ⟨y', ⟨hb, ha⟩, rfl⟩
  have hconn : ∀ A : Set (ℂ × ℝ), Convex ℝ A →
      IsPreconnected (Subtype.val '' (ι ⁻¹' (B ∩ A))) := by
    intro A hA
    apply IsPreconnected.image _ _ continuous_subtype_val.continuousOn
    apply hι.isInducing.isPreconnected_image.mp
    rw [image_preimage_eq_inter_range, hrange]
    have : B ∩ A ∩ (T ∩ {v | v.2 = 0}) = B ∩ (A ∩ {v : ℂ × ℝ | v.2 = 0}) := by
      ext v
      constructor
      · rintro ⟨⟨hb, ha⟩, _, hc⟩
        exact ⟨hb, ha, hc⟩
      · rintro ⟨hb, ha, hc⟩
        exact ⟨⟨hb, ha⟩, hBT hb, hc⟩
    rw [this]
    exact ((convex_ball _ _).inter (hA.inter side_convex_snd_zero)).isPreconnected
  have hplus := hconn _ side_convex_im_pos
  have hminus := hconn _ side_convex_im_neg
  have hplus_sub : Subtype.val '' (ι ⁻¹' (B ∩ {v : ℂ × ℝ | 0 < v.1.im})) ⊆ P ∪ Q := by
    intro y hy
    obtain ⟨hyN, hy'⟩ := (hmem _ y).mp hy
    exact hsides y ⟨hNU hyN, hNM hyN⟩ (ne_of_gt hy')
  have hminus_sub : Subtype.val '' (ι ⁻¹' (B ∩ {v : ℂ × ℝ | v.1.im < 0})) ⊆ P ∪ Q := by
    intro y hy
    obtain ⟨hyN, hy'⟩ := (hmem _ y).mp hy
    exact hsides y ⟨hNU hyN, hNM hyN⟩ (ne_of_lt hy')
  have hcurveN : ∀ y ∈ N, (g y).1.im = 0 → y ∉ P ∧ y ∉ Q :=
    fun y hy h0 => hcurve y ⟨hNU hy, hNM hy⟩ h0
  obtain ⟨p, hpN, hpP⟩ := mem_closure_iff.mp hzP N hNopen hzN
  obtain ⟨p', hp'N, hp'Q⟩ := mem_closure_iff.mp hzQ N hNopen hzN
  have hpos : ∀ {R : Set X}, Subtype.val '' (ι ⁻¹' (B ∩ {v : ℂ × ℝ | 0 < v.1.im})) ⊆ R →
      ∀ y ∈ N, 0 < (g y).1.im → y ∈ R :=
    fun hR y hy h => hR ((hmem _ y).mpr ⟨hy, h⟩)
  have hneg : ∀ {R : Set X}, Subtype.val '' (ι ⁻¹' (B ∩ {v : ℂ × ℝ | v.1.im < 0})) ⊆ R →
      ∀ y ∈ N, (g y).1.im < 0 → y ∈ R :=
    fun hR y hy h => hR ((hmem _ y).mpr ⟨hy, h⟩)
  rcases hplus.subset_or_subset hP hQ hPQ hplus_sub with hpP' | hpQ' <;>
    rcases hminus.subset_or_subset hP hQ hPQ hminus_sub with hmP' | hmQ'
  · -- both sides in `P`: then `Q` cannot meet `N`
    exfalso
    rcases lt_trichotomy (g p').1.im 0 with hlt | heq | hgt
    · exact disjoint_left.mp hPQ (hneg hmP' p' hp'N hlt) hp'Q
    · exact (hcurveN p' hp'N heq).2 hp'Q
    · exact disjoint_left.mp hPQ (hpos hpP' p' hp'N hgt) hp'Q
  · refine ⟨1, Or.inl rfl, N, hNopen, hzN, hNU, fun y hy => ?_⟩
    simp only [one_mul]
    exact side_sides_iff hPQ hcurveN (hpos hpP') (hneg hmQ') y hy
  · refine ⟨-1, Or.inr rfl, N, hNopen, hzN, hNU, fun y hy => ?_⟩
    simp only [neg_one_mul, neg_pos, neg_lt_zero]
    exact (side_sides_iff hPQ.symm (fun y hy h0 => (hcurveN y hy h0).symm) (hpos hpQ')
      (hneg hmP') y hy).symm
  · -- both sides in `Q`: then `P` cannot meet `N`
    exfalso
    rcases lt_trichotomy (g p).1.im 0 with hlt | heq | hgt
    · exact disjoint_left.mp hPQ hpP (hneg hmQ' p hpN hlt)
    · exact (hcurveN p hpN heq).1 hpP
    · exact disjoint_left.mp hPQ hpP (hpos hpQ' p hpN hgt)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.side_sign, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Side.lean:154-194, lib 73afa41051ce.
theorem side_sign {q : Y → E} {d : C(Disk, Y)} (hq : IsLocalHomeomorph q)
    {z : Disk} {U V : Set Disk} {O : Set Y} {φ : OpenPartialHomeomorph E (ℂ × ℝ)}
    (hU : IsOpen U) (hV : IsOpen V) (hzU : z ∈ U) (hdis : Disjoint U V) (hiU : InjOn d U)
    (hcover : d ⁻¹' O = U ∪ V) (hO : IsOpen O) (hqi : InjOn q O)
    (hsource : q '' O = φ.source)
    (hsheet : ∀ x ∈ O, x ∈ d '' U ↔ (φ (q x)).2 = 0)
    {P Q M : Set Disk} (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : Disjoint P Q) (hM : M ∈ 𝓝 z)
    (hsides : ∀ y ∈ U ∩ M, (φ (q (d y))).1.im ≠ 0 → y ∈ P ∪ Q)
    (hcurve : ∀ y ∈ U ∩ M, (φ (q (d y))).1.im = 0 → y ∉ P ∧ y ∉ Q)
    (hzP : z ∈ closure P) (hzQ : z ∈ closure Q) :
    ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ ∃ N : Set Disk, IsOpen N ∧ z ∈ N ∧ N ⊆ U ∧
      ∀ y ∈ N, (y ∈ P ↔ 0 < κ * (φ (q (d y))).1.im) ∧
        (y ∈ Q ↔ κ * (φ (q (d y))).1.im < 0) := by
  have hmaps : MapsTo d U O := fun y hy => (show y ∈ d ⁻¹' O from hcover ▸ Or.inl hy)
  -- `d` embeds the sheet `U` (the closed-map argument of `isEmbedding_of_two_sheet_partition`)
  have hdU : IsEmbedding (U.domRestrict d) :=
    isEmbedding_of_two_sheet_partition d d.continuous.isClosedMap hV hdis hcover hiU
  -- `q` is an open embedding on `O`, as in `coordinateLocusHomeomorph` (CrossingConnected.lean)
  have hqo : IsOpenEmbedding (O.domRestrict q) :=
    (hq.comp hO.isOpenEmbedding_subtypeVal.isLocalHomeomorph).isOpenEmbedding_of_injective
      hqi.injective
  let a : U → O := fun y => ⟨d y, hmaps y.property⟩
  have ha : IsEmbedding a := hdU.codRestrict O fun y => hmaps y.property
  have hsrc : ∀ y : U, O.domRestrict q (a y) ∈ φ.source := fun y =>
    hsource ▸ mem_image_of_mem q (hmaps y.property)
  have hemb : IsEmbedding (U.domRestrict (fun y => φ (q (d y)))) :=
    φ.isOpenEmbedding_restrict.isEmbedding.comp
      ((hqo.isEmbedding.comp ha).codRestrict φ.source hsrc)
  have hrange : range (U.domRestrict (fun y => φ (q (d y)))) =
      φ.target ∩ {v : ℂ × ℝ | v.2 = 0} := by
    ext v
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨φ.map_source (hsrc y), (hsheet (d y) (hmaps y.property)).mp ⟨y, y.property, rfl⟩⟩
    · rintro ⟨hvT, hv2⟩
      obtain ⟨x, hxO, hqx⟩ := hsource.symm ▸ φ.map_target hvT
      have heq : φ (q x) = v := by rw [hqx]; exact φ.right_inv hvT
      obtain ⟨y, hyU, rfl⟩ := (hsheet x hxO).mpr (heq ▸ hv2)
      exact ⟨⟨y, hyU⟩, heq⟩
  exact side_sign_of_isEmbedding hU hzU (fun y => φ (q (d y))) φ.open_target hemb hrange
    hP hQ hPQ hM hsides hcurve hzP hzQ

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.sideSwap, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Side.lean:198-207, lib 73afa41051ce.
/-- The linear involution `(ζ, t) ↦ (ζ.re + t i, ζ.im)` of `ℂ × ℝ`. It exchanges the two
coordinate planes `{t = 0}` and `{Im ζ = 0}` and fixes their intersection line pointwise. -/
noncomputable def sideSwap : (ℂ × ℝ) ≃L[ℝ] (ℂ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (⟨v.1.re, v.2⟩, v.1.im)
      invFun := fun v => (⟨v.1.re, v.2⟩, v.1.im)
      map_add' := fun v w => by refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
      map_smul' := fun c v => by refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
      left_inv := fun v => by refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
      right_inv := fun v => by refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp }

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.side_sign_snd, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Side.lean:267-283, lib 73afa41051ce.
/-- `side_sign` on the second sheet `V = {Im ζ = 0}` of an interior crossing chart, where the
crossing curve is `{t = 0}`: the two sides are `κ t > 0` and `κ t < 0`. -/
theorem side_sign_snd {q : Y → E} {d : C(Disk, Y)} (hq : IsLocalHomeomorph q)
    {w : Disk} {U V : Set Disk} {O : Set Y} {φ : OpenPartialHomeomorph E (ℂ × ℝ)}
    (hU : IsOpen U) (hV : IsOpen V) (hwV : w ∈ V) (hdis : Disjoint U V) (hiV : InjOn d V)
    (hcover : d ⁻¹' O = U ∪ V) (hO : IsOpen O) (hqi : InjOn q O)
    (hsource : q '' O = φ.source)
    (hsheet : ∀ x ∈ O, x ∈ d '' V ↔ (φ (q x)).1.im = 0)
    {P Q M : Set Disk} (hP : IsOpen P) (hQ : IsOpen Q) (hPQ : Disjoint P Q) (hM : M ∈ 𝓝 w)
    (hsides : ∀ y ∈ V ∩ M, (φ (q (d y))).2 ≠ 0 → y ∈ P ∪ Q)
    (hcurve : ∀ y ∈ V ∩ M, (φ (q (d y))).2 = 0 → y ∉ P ∧ y ∉ Q)
    (hwP : w ∈ closure P) (hwQ : w ∈ closure Q) :
    ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ ∃ N : Set Disk, IsOpen N ∧ w ∈ N ∧ N ⊆ V ∧
      ∀ y ∈ N, (y ∈ P ↔ 0 < κ * (φ (q (d y))).2) ∧
        (y ∈ Q ↔ κ * (φ (q (d y))).2 < 0) :=
  side_sign (φ := φ.transHomeomorph sideSwap.toHomeomorph) hq hV hU hwV hdis.symm hiV
    (by rw [hcover, union_comm]) hO hqi hsource hsheet hP hQ hPQ hM hsides hcurve hwP hwQ

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end
end
