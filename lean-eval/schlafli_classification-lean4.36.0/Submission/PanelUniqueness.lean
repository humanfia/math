import Submission.PanelNormals

noncomputable section

namespace Submission.PanelUniqueness

open LeanEval.Geometry.SchlafliClassification
open Module
open Submission.FlagInvariants
open Submission.FlagPanels
open Submission.PanelNormals
open Submission.SymmetryInvariants

/-- Two nonidentity orthogonal maps which fix the same codimension-one
subfamily of a basis are equal. -/
theorem linearIsometryEquiv_eq_of_fixing_basis_compl
    {d : ℕ} (b : Basis (Fin d) ℝ (E d)) (i : Fin d)
    (φ ψ : E d ≃ₗᵢ[ℝ] E d)
    (hφfix : ∀ k, k ≠ i → φ (b k) = b k)
    (hψfix : ∀ k, k ≠ i → ψ (b k) = b k)
    (hφmove : φ (b i) ≠ b i)
    (hψmove : ψ (b i) ≠ b i) :
    φ = ψ := by
  classical
  let U : Submodule ℝ (E d) :=
    Submodule.span ℝ
      (Set.range (fun k : {k : Fin d // k ≠ i} => b k))
  have hrestricted :
      LinearIndependent ℝ
        (fun k : {k : Fin d // k ≠ i} => b k) :=
    b.linearIndependent.comp Subtype.val Subtype.val_injective
  have hUfinrank :
      Module.finrank ℝ U = d - 1 := by
    rw [show Module.finrank ℝ U =
        Fintype.card {k : Fin d // k ≠ i} by
      exact finrank_span_eq_card hrestricted]
    simp
  have hUperpFinrank :
      Module.finrank ℝ Uᗮ = 1 := by
    apply Submodule.finrank_add_finrank_orthogonal'
    rw [hUfinrank]
    simp
    have := i.isLt
    omega
  have hφU {x : E d} (hx : x ∈ U) :
      φ x = x := by
    apply LinearMap.eqOn_span
      (f := φ.toLinearMap)
      (g := LinearMap.id (R := ℝ) (M := E d))
      (s := Set.range
        (fun k : {k : Fin d // k ≠ i} => b k))
    · rintro _ ⟨k, rfl⟩
      simpa using hφfix k k.property
    · exact hx
  have hψU {x : E d} (hx : x ∈ U) :
      ψ x = x := by
    apply LinearMap.eqOn_span
      (f := ψ.toLinearMap)
      (g := LinearMap.id (R := ℝ) (M := E d))
      (s := Set.range
        (fun k : {k : Fin d // k ≠ i} => b k))
    · rintro _ ⟨k, rfl⟩
      simpa using hψfix k k.property
    · exact hx
  let a : E d := φ (b i) - b i
  let c : E d := ψ (b i) - b i
  have ha : a ≠ 0 := by
    simpa [a, sub_ne_zero] using hφmove
  have hc : c ≠ 0 := by
    simpa [c, sub_ne_zero] using hψmove
  have haU : a ∈ Uᗮ := by
    apply U.sub_mem_orthogonal_of_inner_right
    intro u
    calc
      inner ℝ (u : E d) (φ (b i)) =
          inner ℝ (φ (u : E d)) (φ (b i)) := by
        rw [hφU u.property]
      _ = inner ℝ (u : E d) (b i) :=
        φ.inner_map_map (u : E d) (b i)
  have hcU : c ∈ Uᗮ := by
    apply U.sub_mem_orthogonal_of_inner_right
    intro u
    calc
      inner ℝ (u : E d) (ψ (b i)) =
          inner ℝ (ψ (u : E d)) (ψ (b i)) := by
        rw [hψU u.property]
      _ = inner ℝ (u : E d) (b i) :=
        ψ.inner_map_map (u : E d) (b i)
  let aU : Uᗮ := ⟨a, haU⟩
  let cU : Uᗮ := ⟨c, hcU⟩
  have haU_ne : aU ≠ 0 := by
    intro h
    apply ha
    exact congrArg Subtype.val h
  obtain ⟨r, hr⟩ :=
    exists_smul_eq_of_finrank_eq_one
      hUperpFinrank haU_ne cU
  have hrc : r • a = c := by
    simpa [aU, cU] using congrArg Subtype.val hr
  have hr_ne : r ≠ 0 := by
    intro hrzero
    apply hc
    rw [← hrc, hrzero]
    simp
  have hφsum :
      b i + a = φ (b i) := by
    simp [a]
  have hψsum :
      b i + c = ψ (b i) := by
    simp [c]
  have hφinner :=
    φ.inner_map_map (b i) (b i)
  rw [← hφsum, real_inner_add_add_self] at hφinner
  have hψinner :=
    ψ.inner_map_map (b i) (b i)
  rw [← hψsum, ← hrc, real_inner_add_add_self] at hψinner
  simp only [real_inner_smul_right,
    real_inner_smul_left] at hψinner
  have hfactor :
      r * (r - 1) * inner ℝ a a = 0 := by
    linear_combination hψinner - r * hφinner
  have hr_one : r = 1 := by
    rcases mul_eq_zero.mp hfactor with hfirst | haa
    · rcases mul_eq_zero.mp hfirst with hrzero | hrsub
      · exact False.elim (hr_ne hrzero)
      · exact sub_eq_zero.mp hrsub
    · exact False.elim
        ((ne_of_gt ((real_inner_self_pos).2 ha)) haa)
  have hi : φ (b i) = ψ (b i) := by
    have hac : a = c := by
      simpa [hr_one] using hrc
    exact sub_left_injective hac
  apply b.ext_linearIsometryEquiv
  intro k
  by_cases hki : k = i
  · subst k
    exact hi
  · exact (hφfix k hki).trans (hψfix k hki).symm

/-- A weak diamond hypothesis supplies existence of a distinct mate in
every panel, without yet asserting uniqueness. -/
def HasPanelMates {d : ℕ} (P : ConvexPolytope d) : Prop :=
  ∀ (F : P.Flag) (i : Fin d),
    ∃ G : P.Flag, G ≠ F ∧ SamePanelAt F G i

/-- Canonical transport to a flag in the same panel fixes every
unchanged radial centroid vector. -/
theorem flagTransport_radial_fixed_of_samePanel {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    {F G : P.Flag} {i : Fin d}
    (hpanel : SamePanelAt F G i)
    (k : Fin d) (hki : k ≠ i) :
    (flagTransport P hP F G).linearIsometryEquiv
        (radialCentroidBasis P hP F k) =
      radialCentroidBasis P hP F k := by
  let φ := flagTransport P hP F G
  let hφ : P.isSymmetry φ :=
    flagTransport_isSymmetry P hP F G
  have hface :
      (φ : E d → E d) '' F.face k =
        F.face k :=
    (flagTransport_faces P hP F G k).trans
      (hpanel k hki).symm
  have hcentroid :
      φ (flagCentroid P F k) =
        flagCentroid P F k :=
    symmetry_faceCentroid P φ hφ (F.isFace k) hface
  rw [radialCentroidBasis_apply]
  calc
    φ.linearIsometryEquiv
        (flagCentroid P F k - vertexCentroid P) =
        φ (flagCentroid P F k) - vertexCentroid P :=
      symmetry_centered_apply P φ hφ
        (flagCentroid P F k)
    _ = flagCentroid P F k - vertexCentroid P := by
      rw [hcentroid]

/-- Transport to a genuinely different flag in a panel moves the
remaining radial centroid basis vector. -/
theorem flagTransport_radial_moved_of_ne_samePanel {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    {F G : P.Flag} {i : Fin d}
    (hGF : G ≠ F) (hpanel : SamePanelAt F G i) :
    (flagTransport P hP F G).linearIsometryEquiv
        (radialCentroidBasis P hP F i) ≠
      radialCentroidBasis P hP F i := by
  intro hfixed
  let φ := flagTransport P hP F G
  let hφ : P.isSymmetry φ :=
    flagTransport_isSymmetry P hP F G
  have hlinear :
      φ.linearIsometryEquiv =
        LinearIsometryEquiv.refl ℝ (E d) := by
    apply (radialCentroidBasis P hP F).ext_linearIsometryEquiv
    intro k
    by_cases hki : k = i
    · subst k
      simpa [φ] using hfixed
    · simpa [φ] using
        flagTransport_radial_fixed_of_samePanel
          P hP hpanel k hki
  have hidentity :
      φ = AffineIsometryEquiv.refl ℝ (E d) := by
    apply AffineIsometryEquiv.ext
    intro x
    have hx := symmetry_centered_apply P φ hφ x
    rw [hlinear] at hx
    simpa using (sub_left_injective hx).symm
  have hFG : F = G := by
    apply flag_eq_of_faces P
    intro k
    have hk := flagTransport_faces P hP F G k
    rw [show flagTransport P hP F G =
        AffineIsometryEquiv.refl ℝ (E d) from hidentity] at hk
    simpa using hk
  exact hGF hFG.symm

/-- Regular flag transitivity makes a distinct mate in a fixed panel
unique. -/
theorem panelMate_unique_of_regular {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    {F G H : P.Flag} {i : Fin d}
    (hGF : G ≠ F) (hFG : SamePanelAt F G i)
    (hHF : H ≠ F) (hFH : SamePanelAt F H i) :
    G = H := by
  let φG := flagTransport P hP F G
  let φH := flagTransport P hP F H
  have hlinear :
      φG.linearIsometryEquiv =
        φH.linearIsometryEquiv := by
    apply linearIsometryEquiv_eq_of_fixing_basis_compl
      (radialCentroidBasis P hP F) i
    · exact fun k hki =>
        flagTransport_radial_fixed_of_samePanel
          P hP hFG k hki
    · exact fun k hki =>
        flagTransport_radial_fixed_of_samePanel
          P hP hFH k hki
    · exact flagTransport_radial_moved_of_ne_samePanel
        P hP hGF hFG
    · exact flagTransport_radial_moved_of_ne_samePanel
        P hP hHF hFH
  have htransport : φG = φH := by
    apply AffineIsometryEquiv.ext
    intro x
    have hG :=
      symmetry_centered_apply P φG
        (flagTransport_isSymmetry P hP F G) x
    have hH :=
      symmetry_centered_apply P φH
        (flagTransport_isSymmetry P hP F H) x
    have hx :=
      LinearIsometryEquiv.congr_fun hlinear
        (x - vertexCentroid P)
    rw [hG, hH] at hx
    exact sub_left_injective hx
  apply flag_eq_of_faces P
  intro k
  calc
    G.face k =
        (φG : E d → E d) '' F.face k :=
      (flagTransport_faces P hP F G k).symm
    _ = (φH : E d → E d) '' F.face k := by
      rw [htransport]
    _ = H.face k :=
      flagTransport_faces P hP F H k

/-- For a regular polytope, geometric existence of panel mates already
implies the full diamond property. -/
theorem hasDiamondPanels_of_regular_of_hasPanelMates {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hmates : HasPanelMates P) :
    HasDiamondPanels P := by
  intro F i
  rcases hmates F i with ⟨G, hGF, hpanel⟩
  refine ⟨G, ⟨hGF, hpanel⟩, ?_⟩
  intro H hH
  exact (panelMate_unique_of_regular
    (F := F) (G := G) (H := H) (i := i) P hP
    hGF hpanel hH.1 hH.2).symm

end Submission.PanelUniqueness
