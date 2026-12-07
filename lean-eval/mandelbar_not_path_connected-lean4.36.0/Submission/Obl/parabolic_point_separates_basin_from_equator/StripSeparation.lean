import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_point_separates_basin_from_equator.Quadrant
import Submission.Obl.parabolic_point_separates_basin_from_equator.Escaping
import Submission.Obl.parabolic_point_separates_basin_from_equator.AccessDisjoint
import Submission.Obl.parabolic_point_separates_basin_from_equator.AttractingArc
import Submission.Obl.parabolic_point_separates_basin_from_equator.CompactConnections
import Submission.Obl.parabolic_point_separates_basin_from_equator.FilledTopology

open Set Filter Topology Metric Function
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate unitInterval

namespace Submission.Obl.parabolic_point_separates_basin_from_equator

/-- An attracting translation ray and the repelling real ray cannot be joined
inside the filled set while avoiding their common parabolic endpoint. The two
sides are detected by a quadrant in the repelling coordinate. -/
lemma equator_excluded_of_attracting_ray {c z : ℂ} {Ψ : ℂ → ℂ} {R x A : ℝ}
    {ρ : ℝ → ℂ}
    (hΨd : DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R})
    (hΨi : InjOn Ψ {ξ : ℂ | ξ.re < -R})
    (hΨt : Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z))
    (hΨeq : ∀ ξ : ℂ, ξ.re < -R - 1 →
      (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2))
    (hE : ∀ t : ℝ, t < -R → Ψ (t : ℂ) ∈ filled c)
    (hx : x < -R - 3)
    (hρc : ContinuousOn ρ (Ici A)) (hρi : InjOn ρ (Ici A))
    (hρt : Tendsto ρ atTop (𝓝 z))
    (hρstep : ∀ t : ℝ, A ≤ t → (Tantibar c)^[5] (ρ t) = ρ (t + 1 / 2))
    (hρC : MapsTo ρ (Ici A) (characteristic c z))
    (hc : c ∈ characteristic c z) (hCc : IsPreconnected (characteristic c z))
    (hCK : characteristic c z ⊆ filled c \ {z})
    (hLC : LocallyConnectedSpace (filled c)) :
    Ψ (x : ℂ) ∉ connectedComponentIn (filled c \ {z}) c := by
  have hxR : x < -R := by linarith
  obtain ⟨ξ, hξx, hξim, hξesc⟩ := exists_repelling_escaping_upper hΨd hΨi hΨeq hE
    (x := x - 1) (by linarith)
  let M := ξ.im
  have hρfull (t : ℝ) (ht : A ≤ t) :
      (Tantibar c)^[10] (ρ t) = ρ (t + 1) := by
    rw [show 10 = 5 + 5 from rfl, Function.iterate_add_apply,
      hρstep t ht, hρstep _ (by linarith)]
    congr 1
    ring
  obtain ⟨A', hAA', hdisj⟩ := disjoint_opposite_translation_strip
    (x := x) (M := M) hρt hρfull
    (hΨd.continuousOn.mono (fun η hη => hη.1.2.trans_lt hxR))
    (fun η hη => repelling_ne_limit hΨd hΨi hΨt (hη.1.2.trans_lt hxR))
    (fun η hη => repelling_return_step hΨeq (by linarith))
  have htail : Ici A' ⊆ Ici A := Ici_subset_Ici.mpr hAA'
  have hρne (t : ℝ) (ht : A ≤ t) : ρ t ≠ z := (hCK (hρC ht)).2
  obtain ⟨α, hαi, hα0, hα1, hαrange⟩ := exists_attracting_arc
    (hρc.mono htail) (hρi.mono htail) (fun t ht => hρne t (hAA'.trans ht)) hρt
  have hαC : ρ A' ∈ characteristic c z := hρC hAA'
  have hαcomp := hCc.subset_connectedComponentIn hc hCK hαC
  intro hcomp
  rw [connectedComponentIn_eq hαcomp] at hcomp
  obtain ⟨D, hDc, hDn, hDK, hαD, hxD⟩ :=
    exists_compact_bypass (isCompact_filled c) hLC (hCK hαC) hcomp
  have hzD : z ∉ D := fun hz => (hDK hz).2 rfl
  have hzK : z ∈ filled c := (isClosed_filled c).mem_of_tendsto hρt
    (eventually_atTop.mpr ⟨A, fun t ht => (hCK (hρC ht)).1⟩)
  let D' : Set ℂ := range α ∪ D
  have hD'c : IsCompact D' := (isCompact_range α.continuous).union hDc
  have hD'n : IsPreconnected D' :=
    IsPreconnected.union' ⟨ρ A', ⟨1, hα1⟩, hαD⟩
      (isPreconnected_range α.continuous) hDn.isPreconnected
  have hzD' : z ∈ D' := Or.inl ⟨0, hα0⟩
  have hxD' : Ψ (x : ℂ) ∈ D' := Or.inr hxD
  have hD'K : D' ⊆ filled c := by
    rintro w (hw | hw)
    · rw [hαrange] at hw
      rcases hw with rfl | ⟨t, ht, rfl⟩
      · exact hzK
      · exact (hCK (hρC (hAA'.trans ht))).1
    · exact (hDK hw).1
  obtain ⟨L₀, hL₀, hLD⟩ := repelling_deep_halfplane hΨt
    (hDc.isClosed.isOpen_compl.mem_nhds hzD)
  let L := min L₀ (x - 1)
  have hLx : L < x := by dsimp [L]; linarith [min_le_right L₀ (x - 1)]
  have hLR : L < -R := hLx.trans hxR
  let P : Set ℂ := Complex.reProdIm (Iic L) (Icc (-M) M)
  have hPH : P ⊆ {η : ℂ | η.re < -R} := fun η hη => hη.1.trans_lt hLR
  have hPx : ∀ η ∈ P, η.re < x := fun η hη => hη.1.trans_lt hLx
  have hPD' : Disjoint (Ψ '' P) D' := by
    rw [Set.disjoint_left]
    rintro w ⟨η, hη, rfl⟩ (hwα | hwD)
    · rw [hαrange] at hwα
      rcases hwα with hz | hwα
      · exact repelling_ne_limit hΨd hΨi hΨt (hPH hη) hz
      · exact Set.disjoint_left.mp hdisj hwα
          ⟨η, ⟨(hPx η hη).le, hη.2⟩, rfl⟩
    · exact hLD η (hη.1.trans (min_le_left _ _)) hwD
  let S := horizontalArm Ψ z x ∪ D'
  let T := verticalArm Ψ z x ∪ D'
  have hSc : IsClosed S := (isCompact_horizontalArm hΨd.continuousOn hΨt hxR).isClosed.union
    hD'c.isClosed
  have hTc : IsClosed T := (isCompact_verticalArm hΨd.continuousOn hΨt hxR).isClosed.union
    hD'c.isClosed
  have hST : S ∩ T = D' := by
    apply subset_antisymm
    · rintro w ⟨hwS, hwT⟩
      rcases hwS with hwA | hwD
      · rcases hwT with hwB | hwD
        · rcases arms_inter_subset hΨi hxR ⟨hwA, hwB⟩ with hz | hxw
          · exact hz ▸ hzD'
          · exact hxw ▸ hxD'
        · exact hwD
      · exact hwD
    · intro w hw
      exact ⟨Or.inr hw, Or.inr hw⟩
  have hSK : S ⊆ filled c := by
    rintro w (hw | hw)
    · rcases hw with rfl | ⟨η, hη, rfl⟩
      · exact hzK
      · have hreal : η = (η.re : ℂ) := by apply Complex.ext <;> simp [hη.2]
        rw [hreal]
        exact hE η.re (hη.1.trans_lt hxR)
    · exact hD'K hw
  have hPT : Ψ '' P ⊆ Tᶜ := by
    rintro w hw (hwB | hwD)
    · obtain ⟨η, hη, rfl⟩ := hw
      rcases hwB with hz | ⟨ζ, hζ, heq⟩
      · exact repelling_ne_limit hΨd hΨi hΨt (hPH hη) hz
      · have hζH : ζ.re < -R := hζ.1 ▸ hxR
        have he := hΨi hζH (hPH hη) heq
        have hre := hζ.1
        rw [he] at hre
        exact (hPx η hη).ne hre
    · exact Set.disjoint_left.mp hPD' hw hwD
  obtain ⟨n, hn⟩ := exists_nat_gt (ξ.re + 1 - L)
  let p := ξ - (n : ℂ)
  let q := conj p + 1 / 2
  have hpP : p ∈ P := by
    change p.re ≤ L ∧ -M ≤ p.im ∧ p.im ≤ M
    dsimp [p, M]
    simp only [Complex.sub_re, Complex.natCast_re, Complex.sub_im, Complex.natCast_im,
      sub_zero]
    exact ⟨by linarith, by linarith, le_rfl⟩
  have hqP : q ∈ P := by
    change q.re ≤ L ∧ -M ≤ q.im ∧ q.im ≤ M
    dsimp [q, p, M]
    simp only [Complex.add_re, Complex.conj_re, Complex.sub_re, Complex.natCast_re,
      Complex.add_im, Complex.conj_im, Complex.sub_im, Complex.natCast_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
      sub_zero, zero_div, add_zero]
    exact ⟨by linarith, le_rfl, by linarith⟩
  have hpesc : Ψ p ∉ filled c := by
    intro hpK
    apply hξesc
    have hKn := (iterate_mem_filled_iff (10 * n)).mpr hpK
    rw [Function.iterate_mul, repelling_return_iterate hΨeq (by linarith : ξ.re < -R - 2) n]
      at hKn
    exact hKn
  have hqesc : Ψ q ∉ filled c := by
    have hpdeep : p.re < -R - 1 := by linarith [hPx p hpP]
    rw [show Ψ q = (Tantibar c)^[5] (Ψ p) from (hΨeq p hpdeep).symm]
    exact fun h => hpesc ((iterate_mem_filled_iff 5).mp h)
  have hpathS : JoinedIn Sᶜ (Ψ q) (Ψ p) :=
    (((isClosed_filled c).isOpen_compl.isConnected_iff_isPathConnected.mp
      (exterior_connected c)).joinedIn _ hqesc _ hpesc).mono
        (fun _ hw hS => hw (hSK hS))
  have hPconv : Convex ℝ P :=
    (convex_halfSpace_re_le L).inter
      ((convex_halfSpace_im_ge (-M)).inter (convex_halfSpace_im_le M))
  have hpathT : JoinedIn Tᶜ (Ψ q) (Ψ p) :=
    ((hPconv.isPathConnected ⟨p, hpP⟩).joinedIn _ hqP _ hpP).map
      (hΨd.continuousOn.mono hPH) |>.mono hPT
  obtain ⟨hOo, hOb, hOfr, hOlow⟩ := quadrant_image_geometry hΨd hΨi hΨt hxR
  have hpO : Ψ p ∈ Ψ '' quadrant x :=
    ⟨p, ⟨hPx p hpP, by simpa [p] using hξim⟩, rfl⟩
  have hqO : Ψ q ∉ closure (Ψ '' quadrant x) :=
    hOlow q (hPH hqP) (by simpa [q, p] using neg_neg_of_pos hξim)
  apply parabolic_boundary_conjugacy_germs.no_separation_of_connected_overlap
    hSc hTc (hST ▸ hD'n) hpathS hpathT hOo hOb hpO hqO
  intro w hw
  rcases hOfr hw with hwA | hwB
  · exact Or.inl (Or.inl hwA)
  · exact Or.inr (Or.inl hwB)

end Submission.Obl.parabolic_point_separates_basin_from_equator
