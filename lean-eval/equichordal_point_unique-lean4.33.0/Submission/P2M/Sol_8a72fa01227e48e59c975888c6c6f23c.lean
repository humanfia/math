import Submission.P2M.Context_69059122cc4646f09bd450129b7fb564
import Submission.Definitions.Def_Geometry_Equichordal_GeneralizedConfig
import Submission.Theorems.Thm_Geometry_Equichordal_hasChordLength_similarity
import Submission.Theorems.Thm_Geometry_Equichordal_isEquichordalPoint_iff
import Submission.Theorems.Thm_Geometry_Equichordal_two_chord_constants_eq_and_dist_lt
import Submission.Theorems.Thm_Geometry_Equichordal_frontierEquiv_of_radialExit
                                                             
                                                                  
                                                               
                                                                           
                                                                    

open LeanEval.Geometry.Equichordal Metric Set Topology Filter
open Geometry.Equichordal

theorem _root_.P2M_Sol_8a72fa01227e48e59c975888c6c6f23c.solution {K : Set Plane}
    (hK : IsCompact K) (hconv : Convex ℝ K)
    (hne : (interior K).Nonempty)
    (hpair : ∃ P Q, P ≠ Q ∧ IsEquichordalPoint K P ∧
      IsEquichordalPoint K Q) :
    Nonempty GeneralizedConfig := by
  obtain ⟨P, Q, hPQ, hPeq, hQeq⟩ := hpair
  obtain ⟨LP, hP⟩ := (isEquichordalPoint_iff K P).mp hPeq
  obtain ⟨LQ, hQ⟩ := (isEquichordalPoint_iff K Q).mp hQeq
  obtain ⟨hL, hdLP, hratio⟩ :=
    two_chord_constants_eq_and_dist_lt hK hconv hP hQ hPQ
  have hQ' : HasChordLength K Q LP := by
    simpa only [hL] using hQ
  let d : ℝ := dist P Q
  have hd : 0 < d := by
    dsimp [d]
    exact dist_pos.mpr hPQ
  have hLPpos : 0 < LP := hP.2.1
  let s : ℝ := LP⁻¹
  have hs : 0 < s := inv_pos.mpr hLPpos
  have hs0 : s ≠ 0 := hs.ne'
  let u : Plane := d⁻¹ • (Q - P)
  have hu : u ∈ sphere (0 : Plane) 1 := by
    rw [mem_sphere_zero_iff_norm]
    dsimp [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd]
    have hnorm : ‖Q - P‖ = d := by
      dsimp [d]
      rw [dist_eq_norm]
      exact norm_sub_rev Q P
    rw [hnorm, inv_mul_cancel₀ hd.ne']
  have hQrepr : Q = P + d • u := by
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
    exact (by module)
  have hzNorm : ‖planeComplexIso u‖ = 1 := by
    rw [planeComplexIso.norm_map]
    simpa only [mem_sphere_zero_iff_norm] using hu
  have hz0 : planeComplexIso u ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hzNorm
    norm_num at hzNorm
  let arot : Circle := ⟨(planeComplexIso u)⁻¹,
    mem_sphere_zero_iff_norm.mpr (by
      rw [norm_inv, hzNorm, inv_one])⟩
  let rot : Plane ≃ₗᵢ[ℝ] Plane :=
    (planeComplexIso.trans (rotation arot)).trans planeComplexIso.symm
  have haxisComplex : planeComplexIso (axisPoint 1) = 1 := by
    simp [planeComplexIso, axisPoint,
      Complex.orthonormalBasisOneI_repr_symm_apply]
  have hrotu : rot u = axisPoint 1 := by
    apply planeComplexIso.injective
    rw [haxisComplex]
    rw [show planeComplexIso (rot u) =
        (arot : ℂ) * planeComplexIso u by
      dsimp [rot]
      simp only [LinearIsometryEquiv.apply_symm_apply]]
    change (planeComplexIso u)⁻¹ * planeComplexIso u = 1
    exact inv_mul_cancel₀ hz0
  let m : Plane := (1 / 2 : ℝ) • (P + Q)
  let T : Plane ≃ₜ Plane :=
    (Homeomorph.subRight m).trans
      (rot.toHomeomorph.trans (Homeomorph.smulOfNeZero s hs0))
  let K' : Set Plane := T '' K
  let b : ℝ := s * d / 2
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have hsd_ratio : s * d = d / LP := by
    dsimp [s]
    field_simp
  have hbhalf : b < 1 / 2 := by
    have hratio' : d / LP < 1 := by
      simpa only [d] using hratio.2
    dsimp [b]
    rw [hsd_ratio]
    linarith
  have hQsubP : Q - P = d • u := by
    rw [hQrepr]
    exact (by module)
  have hPm : P - m = (-d / 2) • u := by
    calc
      P - m = (-1 / 2 : ℝ) • (Q - P) := by
        dsimp [m]
        exact (by module)
      _ = (-d / 2) • u := by rw [hQsubP]; module
  have hQm : Q - m = (d / 2) • u := by
    calc
      Q - m = (1 / 2 : ℝ) • (Q - P) := by
        dsimp [m]
        exact (by module)
      _ = (d / 2) • u := by rw [hQsubP]; module
  have haxis_smul : ∀ r : ℝ, r • axisPoint 1 = axisPoint r := by
    intro r
    apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    ext i
    fin_cases i <;> simp [axisPoint]
  have hTP : T P = axisPoint (-b) := by
    change s • rot (P - m) = axisPoint (-b)
    rw [hPm, map_smul, hrotu, smul_smul, haxis_smul]
    congr 1
    dsimp [b]
    ring
  have hTQ : T Q = axisPoint b := by
    change s • rot (Q - m) = axisPoint b
    rw [hQm, map_smul, hrotu, smul_smul, haxis_smul]
    congr 1
    dsimp [b]
    ring
  have hTcombo : ∀ (X Y : Plane) (c e : ℝ), c + e = 1 →
      T (c • X + e • Y) = c • T X + e • T Y := by
    intro X Y c e hce
    change s • rot (c • X + e • Y - m) =
      c • (s • rot (X - m)) + e • (s • rot (Y - m))
    have harg : c • X + e • Y - m =
        c • (X - m) + e • (Y - m) := by
      calc
        c • X + e • Y - m =
            c • X + e • Y - (c + e) • m := by rw [hce, one_smul]
        _ = c • (X - m) + e • (Y - m) := by module
    calc
      s • rot (c • X + e • Y - m) =
          s • rot (c • (X - m) + e • (Y - m)) := by rw [harg]
      _ = s • (c • rot (X - m) + e • rot (Y - m)) := by
        rw [rot.map_add, rot.map_smul, rot.map_smul]
      _ = c • (s • rot (X - m)) + e • (s • rot (Y - m)) := by
        exact (by module)
  have hK'compact : IsCompact K' := by
    dsimp [K']
    exact hK.image T.continuous
  have hK'convex : Convex ℝ K' := by
    intro X hX Y hY c e hc he hce
    obtain ⟨X₀, hX₀, rfl⟩ := hX
    obtain ⟨Y₀, hY₀, rfl⟩ := hY
    refine ⟨c • X₀ + e • Y₀, hconv hX₀ hY₀ hc he hce, ?_⟩
    exact hTcombo X₀ Y₀ c e hce
  have hTinterior : ∀ {X : Plane}, X ∈ interior K → T X ∈ interior K' := by
    intro X hX
    rw [← T.image_interior K]
    exact mem_image_of_mem T hX
  have transportChord : ∀ (X : Plane), HasChordLength K X LP →
      HasChordLength K' (T X) 1 := by
    intro X hX
    have hsim := hasChordLength_similarity hX hs m rot
    change HasChordLength K' (T X) (s * LP) at hsim
    have hscale : s * LP = 1 := inv_mul_cancel₀ hLPpos.ne'
    rw [hscale] at hsim
    exact hsim
  have hleft : HasChordLength K' (axisPoint (-b)) 1 := by
    rw [← hTP]
    exact transportChord P hP
  have hright : HasChordLength K' (axisPoint b) 1 := by
    rw [← hTQ]
    exact transportChord Q hQ'
  have hK'ne : (interior K').Nonempty :=
    ⟨T hne.some, hTinterior hne.some_mem⟩
  obtain ⟨efront, _hefront⟩ :=
    frontierEquiv_of_radialExit hK'compact hK'convex hK'ne.some_mem
  exact ⟨⟨K', b, hb, hbhalf, hK'compact, hK'convex, hK'ne,
    hleft, hright, efront⟩⟩


