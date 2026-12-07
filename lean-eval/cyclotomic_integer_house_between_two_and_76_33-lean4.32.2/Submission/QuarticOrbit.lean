import Submission.QuarticCases
import Submission.Classification

open NumberField

namespace Submission.QuarticOrbit

set_option maxHeartbeats 0

noncomputable def autOrbit {K : Type*} [Field K] [Algebra ℚ K]
    [Fintype (K ≃ₐ[ℚ] K)] (β : K) : Finset K := by
  classical
  exact Finset.univ.image fun g : K ≃ₐ[ℚ] K => g β

lemma mem_autOrbit_iff {K : Type*} [Field K] [Algebra ℚ K] [Fintype (K ≃ₐ[ℚ] K)]
    (β z : K) : z ∈ autOrbit β ↔ ∃ g : K ≃ₐ[ℚ] K, g β = z := by
  classical
  simp [autOrbit]

lemma map_autOrbit {K : Type*} [Field K] [Algebra ℚ K] [Fintype (K ≃ₐ[ℚ] K)]
    (β : K) (h : K ≃ₐ[ℚ] K) : (autOrbit β).map h.toEmbedding = autOrbit β := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨g, hg⟩ := (mem_autOrbit_iff β y).mp hy
    subst y
    exact (mem_autOrbit_iff β (h (g β))).mpr ⟨h * g, rfl⟩
  · intro hz
    obtain ⟨g, rfl⟩ := (mem_autOrbit_iff β z).mp hz
    apply Finset.mem_map.mpr
    refine ⟨h.symm (g β), ?_, by simp⟩
    exact (mem_autOrbit_iff β (h.symm (g β))).mpr ⟨h.symm * g, rfl⟩

lemma map_autOrbit_sum_pow {K : Type*} [Field K] [Algebra ℚ K]
    [Fintype (K ≃ₐ[ℚ] K)] (β : K) (h : K ≃ₐ[ℚ] K) (k : ℕ) :
    h (∑ z ∈ autOrbit β, z ^ k) = ∑ z ∈ autOrbit β, z ^ k := by
  classical
  rw [map_sum]
  simp only [map_pow]
  calc
    ∑ z ∈ autOrbit β, (h z) ^ k = ∑ z ∈ (autOrbit β).map h.toEmbedding, z ^ k := by
      simp
    _ = ∑ z ∈ autOrbit β, z ^ k := by rw [map_autOrbit]

lemma map_autOrbit_prod {K : Type*} [Field K] [Algebra ℚ K]
    [Fintype (K ≃ₐ[ℚ] K)] (β : K) (h : K ≃ₐ[ℚ] K) :
    h (∏ z ∈ autOrbit β, z) = ∏ z ∈ autOrbit β, z := by
  classical
  rw [map_prod]
  calc
    ∏ z ∈ autOrbit β, h z = ∏ z ∈ (autOrbit β).map h.toEmbedding, z := by
      simp
    _ = ∏ z ∈ autOrbit β, z := by rw [map_autOrbit]

lemma fixed_integral_eq_int
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [IsGalois ℚ K]
    {x : K} (hx_int : IsIntegral ℤ x) (hx_fixed : ∀ g : K ≃ₐ[ℚ] K, g x = x) :
    ∃ z : ℤ, x = (z : K) := by
  obtain ⟨q, hq⟩ :=
    (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := K) x).mpr hx_fixed
  have hq_int : IsIntegral ℤ q := by
    apply (isIntegral_algebraMap_iff (A := ℚ) (B := K)
      (FaithfulSMul.algebraMap_injective ℚ K)).mp
    rwa [hq]
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  refine ⟨z, ?_⟩
  rw [← hq, ← hz]
  norm_num

lemma quadratic_three_distinct_contradiction
    {K : Type*} [Field K] {x y z : K} (p q : K)
    (hx : x ^ 2 + p * x + q = 0)
    (hy : y ^ 2 + p * y + q = 0)
    (hz : z ^ 2 + p * z + q = 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
  have hxy_sum : x + y + p = 0 := by
    have hfactor : (x - y) * (x + y + p) = 0 := by
      linear_combination hx - hy
    exact (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hxy)
  have hxz_sum : x + z + p = 0 := by
    have hfactor : (x - z) * (x + z + p) = 0 := by
      linear_combination hx - hz
    exact (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hxz)
  apply hyz
  linear_combination hxy_sum - hxz_sum

lemma exists_integer_elementary_symmetric
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [IsGalois ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β) (g a b : K ≃ₐ[ℚ] K)
    (hg_ne : g β ≠ β) (ha_ne : a β ≠ β) (hag_ne : a β ≠ g β)
    (hb_ne : b β ≠ β) (hbg_ne : b β ≠ g β) (hba_ne : b β ≠ a β)
    (horbit : ∀ c : K ≃ₐ[ℚ] K,
      c β = β ∨ c β = g β ∨ c β = a β ∨ c β = b β) :
    ∃ A B C D : ℤ,
      β + g β + a β + b β = (A : K) ∧
      β * g β + β * a β + β * b β + g β * a β + g β * b β + a β * b β =
        (B : K) ∧
      β * g β * a β + β * g β * b β + β * a β * b β + g β * a β * b β =
        (C : K) ∧
      β * g β * a β * b β = (D : K) := by
  classical
  have horbit_eq : autOrbit β = {β, g β, a β, b β} := by
    ext z
    rw [mem_autOrbit_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      exact horbit c
    · intro hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨g, rfl⟩
      · exact ⟨a, rfl⟩
      · exact ⟨b, rfl⟩
  let s : K := β + g β + a β + b β
  let p2s : K := β ^ 2 + (g β) ^ 2 + (a β) ^ 2 + (b β) ^ 2
  let p3s : K := β ^ 3 + (g β) ^ 3 + (a β) ^ 3 + (b β) ^ 3
  let q : K := β * g β + β * a β + β * b β + g β * a β + g β * b β + a β * b β
  let r : K := β * g β * a β + β * g β * b β + β * a β * b β + g β * a β * b β
  let d : K := β * g β * a β * b β
  have hβg : β ≠ g β := hg_ne.symm
  have hβa : β ≠ a β := ha_ne.symm
  have hβb : β ≠ b β := hb_ne.symm
  have hga : g β ≠ a β := hag_ne.symm
  have hgb : g β ≠ b β := hbg_ne.symm
  have hab : a β ≠ b β := hba_ne.symm
  have hs_fixed (c : K ≃ₐ[ℚ] K) : c s = s := by
    have h := map_autOrbit_sum_pow β c 1
    simpa [s, horbit_eq, hβg, hβa, hβb, hga, hgb, hab, add_assoc] using h
  have hp2_fixed (c : K ≃ₐ[ℚ] K) : c p2s = p2s := by
    have h := map_autOrbit_sum_pow β c 2
    simpa [p2s, horbit_eq, hβg, hβa, hβb, hga, hgb, hab, add_assoc] using h
  have hp3_fixed (c : K ≃ₐ[ℚ] K) : c p3s = p3s := by
    have h := map_autOrbit_sum_pow β c 3
    simpa [p3s, horbit_eq, hβg, hβa, hβb, hga, hgb, hab, add_assoc] using h
  have hd_fixed (c : K ≃ₐ[ℚ] K) : c d = d := by
    have h := map_autOrbit_prod β c
    simpa [d, horbit_eq, hβg, hβa, hβb, hga, hgb, hab, mul_assoc] using h
  have hq_formula : 2 * q = s ^ 2 - p2s := by
    dsimp [q, s, p2s]
    ring
  have hq_fixed (c : K ≃ₐ[ℚ] K) : c q = q := by
    have h := congrArg c hq_formula
    simp only [map_mul, map_ofNat, map_sub, map_pow, hs_fixed, hp2_fixed] at h
    have htwo : (2 : K) * c q = 2 * q := h.trans hq_formula.symm
    exact (mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0)) htwo
  have hr_formula : 6 * r = s ^ 3 - 3 * s * p2s + 2 * p3s := by
    dsimp [r, s, p2s, p3s]
    ring
  have hr_fixed (c : K ≃ₐ[ℚ] K) : c r = r := by
    have h := congrArg c hr_formula
    simp only [map_mul, map_ofNat, map_sub, map_add, map_pow, hs_fixed, hp2_fixed,
      hp3_fixed] at h
    have hsix : (6 : K) * c r = 6 * r := h.trans hr_formula.symm
    exact (mul_left_cancel₀ (by norm_num : (6 : K) ≠ 0)) hsix
  have hg_int : IsIntegral ℤ (g β) := map_isIntegral_int g.toRingHom hβ_int
  have ha_int : IsIntegral ℤ (a β) := map_isIntegral_int a.toRingHom hβ_int
  have hb_int : IsIntegral ℤ (b β) := map_isIntegral_int b.toRingHom hβ_int
  have hs_int : IsIntegral ℤ s := ((hβ_int.add hg_int).add ha_int).add hb_int
  have hq_int : IsIntegral ℤ q := by
    dsimp [q]
    exact (((((hβ_int.mul hg_int).add (hβ_int.mul ha_int)).add (hβ_int.mul hb_int)).add
      (hg_int.mul ha_int)).add (hg_int.mul hb_int)).add (ha_int.mul hb_int)
  have hr_int : IsIntegral ℤ r := by
    dsimp [r]
    exact ((((hβ_int.mul hg_int).mul ha_int).add ((hβ_int.mul hg_int).mul hb_int)).add
      ((hβ_int.mul ha_int).mul hb_int)).add ((hg_int.mul ha_int).mul hb_int)
  have hd_int : IsIntegral ℤ d := ((hβ_int.mul hg_int).mul ha_int).mul hb_int
  obtain ⟨A, hA⟩ := fixed_integral_eq_int hs_int hs_fixed
  obtain ⟨B, hB⟩ := fixed_integral_eq_int hq_int hq_fixed
  obtain ⟨C, hC⟩ := fixed_integral_eq_int hr_int hr_fixed
  obtain ⟨D, hD⟩ := fixed_integral_eq_int hd_int hd_fixed
  exact ⟨A, B, C, D, hA, hB, hC, hD⟩

lemma v4_galois_data
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [IsGalois ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β) (g a b : K ≃ₐ[ℚ] K)
    (hcomm : ∀ (u v : K ≃ₐ[ℚ] K) (x : K), u (v x) = v (u x))
    (hgg : g (g β) = β) (haa : a (a β) = β) (hga : g (a β) = b β)
    (hg_ne : g β ≠ β) (ha_ne : a β ≠ β) (hag_ne : a β ≠ g β)
    (hb_ne : b β ≠ β) (hbg_ne : b β ≠ g β) (hba_ne : b β ≠ a β)
    (horbit : ∀ c : K ≃ₐ[ℚ] K,
      c β = β ∨ c β = g β ∨ c β = a β ∨ c β = b β)
    (A B C D : ℤ)
    (hA : β + g β + a β + b β = (A : K))
    (hB : β * g β + β * a β + β * b β + g β * a β + g β * b β + a β * b β =
      (B : K))
    (hC : β * g β * a β + β * g β * b β + β * a β * b β + g β * a β * b β =
      (C : K))
    (hD : β * g β * a β * b β = (D : K)) :
    ∃ R : ℤ,
      β * g β + a β * b β = (R : K) ∧
      QuarticCases.resolvent A B C D R = 0 ∧
      QuarticCases.galoisCondition A B C D R = true := by
  have hag : a (g β) = b β := by rw [hcomm a g β, hga]
  have hgb : g (b β) = a β := by
    rw [← hga]
    calc
      g (g (a β)) = g (a (g β)) := congrArg g (hcomm g a β)
      _ = a (g (g β)) := hcomm g a (g β)
      _ = a β := by rw [hgg]
  have hab : a (b β) = g β := by
    rw [← hga, hcomm a g (a β), haa]
  have hbb : b (b β) = β := by
    rw [← hga, hcomm b g (a β), hcomm b a β, hab, hgg]
  have hbg : b (g β) = a β := by rw [hcomm b g β, hgb]
  have hba : b (a β) = g β := by rw [hcomm b a β, hab]
  let Rk : K := β * g β + a β * b β
  let δ : K := (β - g β) * (β - a β) * (β - b β) *
    (g β - a β) * (g β - b β) * (a β - b β)
  have hR_fixed (c : K ≃ₐ[ℚ] K) : c Rk = Rk := by
    dsimp [Rk]
    rw [map_add, map_mul, map_mul, hcomm c g β, hcomm c a β, hcomm c b β]
    rcases horbit c with hc | hc | hc | hc
    · rw [hc]
    · rw [hc, hgg, hag, hbg]
      ring
    · rw [hc, hga, haa, hba]
      ring
    · rw [hc, hgb, hab, hbb]
      ring
  have hδ_fixed (c : K ≃ₐ[ℚ] K) : c δ = δ := by
    dsimp [δ]
    simp only [map_mul, map_sub, hcomm c g β, hcomm c a β, hcomm c b β]
    rcases horbit c with hc | hc | hc | hc
    · rw [hc]
    · rw [hc, hgg, hag, hbg]
      ring
    · rw [hc, hga, haa, hba]
      ring
    · rw [hc, hgb, hab, hbb]
      ring
  have hg_int : IsIntegral ℤ (g β) := map_isIntegral_int g.toRingHom hβ_int
  have ha_int : IsIntegral ℤ (a β) := map_isIntegral_int a.toRingHom hβ_int
  have hb_int : IsIntegral ℤ (b β) := map_isIntegral_int b.toRingHom hβ_int
  have hR_int : IsIntegral ℤ Rk := (hβ_int.mul hg_int).add (ha_int.mul hb_int)
  have hδ_int : IsIntegral ℤ δ := by
    dsimp [δ]
    exact (((((hβ_int.sub hg_int).mul (hβ_int.sub ha_int)).mul (hβ_int.sub hb_int)).mul
      (hg_int.sub ha_int)).mul (hg_int.sub hb_int)).mul (ha_int.sub hb_int)
  obtain ⟨R, hR⟩ := fixed_integral_eq_int hR_int hR_fixed
  obtain ⟨E, hE⟩ := fixed_integral_eq_int hδ_int hδ_fixed
  have hresK : ((QuarticCases.resolvent A B C D R : ℤ) : K) = 0 := by
    simp only [QuarticCases.resolvent]
    push_cast
    rw [← hA, ← hB, ← hC, ← hD, ← hR]
    dsimp [Rk]
    ring
  have hres : QuarticCases.resolvent A B C D R = 0 := by exact_mod_cast hresK
  have hdiscK : ((QuarticCases.disc A B C D : ℤ) : K) = δ ^ 2 := by
    simp only [QuarticCases.disc]
    push_cast
    rw [← hA, ← hB, ← hC, ← hD]
    dsimp [δ]
    ring
  have hdisc : QuarticCases.disc A B C D = E ^ 2 := by
    have h := hdiscK
    rw [hE] at h
    exact_mod_cast h
  have hδ_ne : δ ≠ 0 := by
    dsimp [δ]
    apply mul_ne_zero
    · apply mul_ne_zero
      · apply mul_ne_zero
        · apply mul_ne_zero
          · apply mul_ne_zero
            · exact sub_ne_zero.mpr hg_ne.symm
            · exact sub_ne_zero.mpr ha_ne.symm
          · exact sub_ne_zero.mpr hb_ne.symm
        · exact sub_ne_zero.mpr hag_ne.symm
      · exact sub_ne_zero.mpr hbg_ne.symm
    · exact sub_ne_zero.mpr hba_ne.symm
  have hE_ne : E ≠ 0 := by
    intro hzero
    apply hδ_ne
    rw [hE, hzero]
    norm_num
  have hdisc_pos : 0 < QuarticCases.disc A B C D := by
    rw [hdisc]
    exact sq_pos_of_ne_zero hE_ne
  have hdisc_square : QuarticCases.squareInt (QuarticCases.disc A B C D) = true := by
    rw [hdisc]
    exact QuarticCases.squareInt_sq E
  have hgal : QuarticCases.galoisCondition A B C D R = true := by
    simp [QuarticCases.galoisCondition, hdisc_pos, hdisc_square]
  exact ⟨R, hR, hres, hgal⟩

lemma cyclic_galois_data
    {K : Type*} [Field K] [NumberField K] [Algebra ℚ K] [IsGalois ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K) (ι : K →+* ℂ)
    (c : K ≃ₐ[ℚ] K)
    (hcomm : ∀ (u v : K ≃ₐ[ℚ] K) (x : K), u (v x) = v (u x))
    (hc4 : c (c (c (c β))) = β)
    (h01 : c β ≠ β) (h02 : c (c β) ≠ β) (h03 : c (c (c β)) ≠ β)
    (h12 : c (c β) ≠ c β) (h13 : c (c (c β)) ≠ c β)
    (h23 : c (c (c β)) ≠ c (c β))
    (horbit : ∀ h : K ≃ₐ[ℚ] K,
      h β = β ∨ h β = c β ∨ h β = c (c β) ∨ h β = c (c (c β)))
    (A B C D : ℤ)
    (hA : β + c β + c (c β) + c (c (c β)) = (A : K))
    (hB : β * c β + β * c (c β) + β * c (c (c β)) + c β * c (c β) +
      c β * c (c (c β)) + c (c β) * c (c (c β)) = (B : K))
    (hC : β * c β * c (c β) + β * c β * c (c (c β)) +
      β * c (c β) * c (c (c β)) + c β * c (c β) * c (c (c β)) = (C : K))
    (hD : β * c β * c (c β) * c (c (c β)) = (D : K)) :
    ∃ R : ℤ,
      β * c (c β) + c β * c (c (c β)) = (R : K) ∧
      QuarticCases.resolvent A B C D R = 0 ∧
      QuarticCases.galoisCondition A B C D R = true := by
  let Rk : K := β * c (c β) + c β * c (c (c β))
  let q : K := β + c (c β) - c β - c (c (c β))
  let v : K := β * c (c β) - c β * c (c (c β))
  let u : K := (β * c β + c (c β) * c (c (c β))) -
    (β * c (c (c β)) + c β * c (c β))
  let δ : K := (β - c β) * (β - c (c β)) * (β - c (c (c β))) *
    (c β - c (c β)) * (c β - c (c (c β))) * (c (c β) - c (c (c β)))
  have hmaps (h : K ≃ₐ[ℚ] K) :
      h (c β) = c (h β) ∧
      h (c (c β)) = c (c (h β)) ∧
      h (c (c (c β))) = c (c (c (h β))) := by
    have h1 := hcomm h c β
    have h2 : h (c (c β)) = c (c (h β)) := by
      calc
        h (c (c β)) = c (h (c β)) := hcomm h c (c β)
        _ = c (c (h β)) := by rw [h1]
    have h3 : h (c (c (c β))) = c (c (c (h β))) := by
      calc
        h (c (c (c β))) = c (h (c (c β))) := hcomm h c (c (c β))
        _ = c (c (c (h β))) := by rw [h2]
    exact ⟨h1, h2, h3⟩
  have hR_fixed (h : K ≃ₐ[ℚ] K) : h Rk = Rk := by
    obtain ⟨h1, h2, h3⟩ := hmaps h
    dsimp [Rk]
    rw [map_add, map_mul, map_mul, h1, h2, h3]
    rcases horbit h with hh | hh | hh | hh
    all_goals simp only [hh, hc4] <;> ring
  have hqu_fixed (h : K ≃ₐ[ℚ] K) : h (q * u) = q * u := by
    obtain ⟨h1, h2, h3⟩ := hmaps h
    dsimp [q, u]
    simp only [map_mul, map_add, map_sub, h1, h2, h3]
    rcases horbit h with hh | hh | hh | hh
    all_goals simp only [hh, hc4] <;> ring
  have hvu_fixed (h : K ≃ₐ[ℚ] K) : h (v * u) = v * u := by
    obtain ⟨h1, h2, h3⟩ := hmaps h
    dsimp [v, u]
    simp only [map_mul, map_add, map_sub, h1, h2, h3]
    rcases horbit h with hh | hh | hh | hh
    all_goals simp only [hh, hc4] <;> ring
  have huδ_fixed (h : K ≃ₐ[ℚ] K) : h (u * δ) = u * δ := by
    obtain ⟨h1, h2, h3⟩ := hmaps h
    dsimp [u, δ]
    simp only [map_mul, map_add, map_sub, h1, h2, h3]
    rcases horbit h with hh | hh | hh | hh
    all_goals simp only [hh, hc4] <;> ring
  have h1_int : IsIntegral ℤ (c β) := map_isIntegral_int c.toRingHom hβ_int
  have h2_int : IsIntegral ℤ (c (c β)) := map_isIntegral_int c.toRingHom h1_int
  have h3_int : IsIntegral ℤ (c (c (c β))) := map_isIntegral_int c.toRingHom h2_int
  have hR_int : IsIntegral ℤ Rk := (hβ_int.mul h2_int).add (h1_int.mul h3_int)
  have hq_int : IsIntegral ℤ q := ((hβ_int.add h2_int).sub h1_int).sub h3_int
  have hv_int : IsIntegral ℤ v := (hβ_int.mul h2_int).sub (h1_int.mul h3_int)
  have hu_int : IsIntegral ℤ u :=
    ((hβ_int.mul h1_int).add (h2_int.mul h3_int)).sub
      ((hβ_int.mul h3_int).add (h1_int.mul h2_int))
  have hδ_int : IsIntegral ℤ δ := by
    dsimp [δ]
    exact (((((hβ_int.sub h1_int).mul (hβ_int.sub h2_int)).mul (hβ_int.sub h3_int)).mul
      (h1_int.sub h2_int)).mul (h1_int.sub h3_int)).mul (h2_int.sub h3_int)
  obtain ⟨R, hR⟩ := fixed_integral_eq_int hR_int hR_fixed
  obtain ⟨EQU, hEQU⟩ := fixed_integral_eq_int (hq_int.mul hu_int) hqu_fixed
  obtain ⟨EVU, hEVU⟩ := fixed_integral_eq_int (hv_int.mul hu_int) hvu_fixed
  obtain ⟨EUD, hEUD⟩ := fixed_integral_eq_int (hu_int.mul hδ_int) huδ_fixed
  let S : ℤ := A ^ 2 - 4 * B + 4 * R
  let V : ℤ := R ^ 2 - 4 * D
  let T : ℤ := B ^ 2 + 2 * B * R - 3 * R ^ 2 - 4 * A * C + 16 * D
  let Δ : ℤ := QuarticCases.disc A B C D
  have hresK : ((QuarticCases.resolvent A B C D R : ℤ) : K) = 0 := by
    simp only [QuarticCases.resolvent]
    push_cast
    rw [← hA, ← hB, ← hC, ← hD, ← hR]
    dsimp [Rk]
    ring
  have hres : QuarticCases.resolvent A B C D R = 0 := by exact_mod_cast hresK
  have hSK : (S : K) = q ^ 2 := by
    dsimp [S, q]
    push_cast
    rw [← hA, ← hB, ← hR]
    dsimp [Rk]
    ring
  have hVK : (V : K) = v ^ 2 := by
    dsimp [V, v]
    push_cast
    rw [← hD, ← hR]
    dsimp [Rk]
    ring
  have hTK : (T : K) = u ^ 2 := by
    dsimp [T, u]
    push_cast
    rw [← hA, ← hB, ← hC, ← hD, ← hR]
    dsimp [Rk]
    ring
  have hΔK : (Δ : K) = δ ^ 2 := by
    dsimp [Δ]
    simp only [QuarticCases.disc]
    push_cast
    rw [← hA, ← hB, ← hC, ← hD]
    dsimp [δ]
    ring
  have hST : S * T = EQU ^ 2 := by
    have hK : ((S * T : ℤ) : K) = (EQU : K) ^ 2 := by
      push_cast
      rw [hSK, hTK, ← hEQU]
      ring
    exact_mod_cast hK
  have hVT : V * T = EVU ^ 2 := by
    have hK : ((V * T : ℤ) : K) = (EVU : K) ^ 2 := by
      push_cast
      rw [hVK, hTK, ← hEVU]
      ring
    exact_mod_cast hK
  have hTΔ : T * Δ = EUD ^ 2 := by
    have hK : ((T * Δ : ℤ) : K) = (EUD : K) ^ 2 := by
      push_cast
      rw [hTK, hΔK, ← hEUD]
      ring
    exact_mod_cast hK
  have hc1_real : c β ∈ NumberField.maximalRealSubfield K := by
    rw [NumberField.mem_maximalRealSubfield_iff]
    intro σ
    exact Helpers.embedding_fixed_by_conj_of_mem_maximalRealSubfield
      hβ_real (σ.comp c.toRingHom)
  have hc2_real : c (c β) ∈ NumberField.maximalRealSubfield K := by
    rw [NumberField.mem_maximalRealSubfield_iff]
    intro σ
    exact Helpers.embedding_fixed_by_conj_of_mem_maximalRealSubfield
      hβ_real (σ.comp (c * c).toRingHom)
  have hc3_real : c (c (c β)) ∈ NumberField.maximalRealSubfield K := by
    rw [NumberField.mem_maximalRealSubfield_iff]
    intro σ
    exact Helpers.embedding_fixed_by_conj_of_mem_maximalRealSubfield
      hβ_real (σ.comp (c * c * c).toRingHom)
  have hq_real : q ∈ NumberField.maximalRealSubfield K := by
    dsimp [q]
    exact sub_mem (sub_mem (add_mem hβ_real hc2_real) hc1_real) hc3_real
  have hv_real : v ∈ NumberField.maximalRealSubfield K := by
    dsimp [v]
    exact sub_mem (mul_mem hβ_real hc2_real) (mul_mem hc1_real hc3_real)
  have hu_real : u ∈ NumberField.maximalRealSubfield K := by
    dsimp [u]
    exact sub_mem (add_mem (mul_mem hβ_real hc1_real) (mul_mem hc2_real hc3_real))
      (add_mem (mul_mem hβ_real hc3_real) (mul_mem hc1_real hc2_real))
  have hδ_real : δ ∈ NumberField.maximalRealSubfield K := by
    dsimp [δ]
    exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem
      (sub_mem hβ_real hc1_real) (sub_mem hβ_real hc2_real))
      (sub_mem hβ_real hc3_real)) (sub_mem hc1_real hc2_real))
      (sub_mem hc1_real hc3_real)) (sub_mem hc2_real hc3_real)
  have real_square {x : K} (hx_real : x ∈ NumberField.maximalRealSubfield K)
      {Z : ℤ} (hZ : (Z : K) = x ^ 2) : (Z : ℝ) = (ι x).re ^ 2 := by
    have him := Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield hx_real ι
    have hcoe : ι x = (((ι x).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp
      · simpa using him
    have h := congrArg ι hZ
    rw [map_intCast, map_pow, hcoe] at h
    exact_mod_cast h
  have hSreal := real_square hq_real hSK
  have hVreal := real_square hv_real hVK
  have hTreal := real_square hu_real hTK
  have hΔreal := real_square hδ_real hΔK
  have hu_factor : u = (β - c (c β)) * (c β - c (c (c β))) := by
    dsimp [u]
    ring
  have hu_ne : u ≠ 0 := by
    rw [hu_factor]
    exact mul_ne_zero (sub_ne_zero.mpr h02.symm) (sub_ne_zero.mpr h13.symm)
  have hδ_ne : δ ≠ 0 := by
    dsimp [δ]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (sub_ne_zero.mpr h01.symm) (sub_ne_zero.mpr h02.symm))
      (sub_ne_zero.mpr h03.symm)) (sub_ne_zero.mpr h12.symm))
      (sub_ne_zero.mpr h13.symm)) (sub_ne_zero.mpr h23.symm)
  have hu_re_ne : (ι u).re ≠ 0 := by
    intro hre
    apply hu_ne
    apply ι.injective
    have him := Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield hu_real ι
    apply Complex.ext
    · simp [hre]
    · simp at him ⊢
      exact him
  have hδ_re_ne : (ι δ).re ≠ 0 := by
    intro hre
    apply hδ_ne
    apply ι.injective
    have him := Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield hδ_real ι
    apply Complex.ext
    · simp [hre]
    · simp at him ⊢
      exact him
  have hS_nonnegR : (0 : ℝ) ≤ (S : ℝ) := by rw [hSreal]; exact sq_nonneg _
  have hV_nonnegR : (0 : ℝ) ≤ (V : ℝ) := by rw [hVreal]; exact sq_nonneg _
  have hT_posR : (0 : ℝ) < (T : ℝ) := by rw [hTreal]; exact sq_pos_of_ne_zero hu_re_ne
  have hΔ_posR : (0 : ℝ) < (Δ : ℝ) := by rw [hΔreal]; exact sq_pos_of_ne_zero hδ_re_ne
  have hS_nonneg : 0 ≤ S := by exact_mod_cast hS_nonnegR
  have hV_nonneg : 0 ≤ V := by exact_mod_cast hV_nonnegR
  have hT_pos : 0 < T := by exact_mod_cast hT_posR
  have hΔ_pos : 0 < Δ := by exact_mod_cast hΔ_posR
  have hSV : S ≠ 0 ∨ V ≠ 0 := by
    by_contra hnot
    push Not at hnot
    have hqzero : q = 0 := by
      have hsquare : q ^ 2 = 0 := by rw [← hSK, hnot.1]; norm_num
      exact eq_zero_of_pow_eq_zero hsquare
    have hvzero : v = 0 := by
      have hsquare : v ^ 2 = 0 := by rw [← hVK, hnot.2]; norm_num
      exact eq_zero_of_pow_eq_zero hsquare
    have hfactor : (β - c β) * (β - c (c (c β))) = 0 := by
      dsimp [q] at hqzero
      dsimp [v] at hvzero
      linear_combination β * hqzero - hvzero
    rcases mul_eq_zero.mp hfactor with h | h
    · exact h01 (sub_eq_zero.mp h).symm
    · exact h03 (sub_eq_zero.mp h).symm
  have hsqTΔ : QuarticCases.squareInt (T * Δ) = true := by
    rw [hTΔ]
    exact QuarticCases.squareInt_sq EUD
  have hsqST : QuarticCases.squareInt (S * T) = true := by
    rw [hST]
    exact QuarticCases.squareInt_sq EQU
  have hsqVT : QuarticCases.squareInt (V * T) = true := by
    rw [hVT]
    exact QuarticCases.squareInt_sq EVU
  have hgal : QuarticCases.galoisCondition A B C D R = true := by
    have hS' : 0 ≤ A ^ 2 - 4 * B + 4 * R := by simpa [S] using hS_nonneg
    have hV' : 4 * D ≤ R ^ 2 := by dsimp [V] at hV_nonneg; omega
    have hT' : 0 < B ^ 2 + 2 * B * R - 3 * R ^ 2 - 4 * A * C + 16 * D := by
      simpa [T] using hT_pos
    have hΔ' : 0 < QuarticCases.disc A B C D := by simpa [Δ] using hΔ_pos
    have hSV' : A ^ 2 - 4 * B + 4 * R ≠ 0 ∨ R ^ 2 - 4 * D ≠ 0 := by
      simpa [S, V] using hSV
    have hsqTΔ' : QuarticCases.squareInt
        ((B ^ 2 + 2 * B * R - 3 * R ^ 2 - 4 * A * C + 16 * D) *
          QuarticCases.disc A B C D) = true := by simpa [T, Δ] using hsqTΔ
    have hsqST' : QuarticCases.squareInt
        ((A ^ 2 - 4 * B + 4 * R) *
          (B ^ 2 + 2 * B * R - 3 * R ^ 2 - 4 * A * C + 16 * D)) = true := by
      simpa [S, T] using hsqST
    have hsqVT' : QuarticCases.squareInt
        ((R ^ 2 - 4 * D) *
          (B ^ 2 + 2 * B * R - 3 * R ^ 2 - 4 * A * C + 16 * D)) = true := by
      simpa [V, T] using hsqVT
    simp [QuarticCases.galoisCondition, hΔ', hS', hV', hT', hSV', hsqTΔ',
      hsqST', hsqVT']
  exact ⟨R, hR, hres, hgal⟩

theorem conclusion_of_exact_four_element_galois_orbit
    {K : Type*} [Field K] [NumberField K] [alg : Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ) (g a b : K ≃ₐ[ℚ] K)
    (hpos : 1 < (ι β).re) (hneg : (ι (g β)).re < -1)
    (hmin : ∀ d : K ≃ₐ[ℚ] K, (ι (g β)).re ≤ (ι (d β)).re)
    (hmax : ∀ d : K ≃ₐ[ℚ] K, (ι (d β)).re ≤ (ι β).re)
    (hg_ne : g β ≠ β) (ha_ne : a β ≠ β) (hag_ne : a β ≠ g β)
    (hb_ne : b β ≠ β) (hbg_ne : b β ≠ g β) (hba_ne : b β ≠ a β)
    (horbit : ∀ d : K ≃ₐ[ℚ] K,
      d β = β ∨ d β = g β ∨ d β = a β ∨ d β = b β) :
    house β = (Real.sqrt 7 + Real.sqrt 3) / 2 ∨
      house β = Real.sqrt 5 ∨
      house β = 1 + 2 * Real.cos (2 * Real.pi / 7) ∨
      house β = (1 + Real.sqrt 5) / Real.sqrt 2 ∨
      house β = (1 + Real.sqrt 13) / 2 := by
  have halg : alg = (DivisionRing.toRatAlgebra : Algebra ℚ K) := Subsingleton.elim _ _
  cases halg
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  have hcomm (u v : K ≃ₐ[ℚ] K) (x : K) : u (v x) = v (u x) := by
    have h := congrArg (fun e : K ≃ₐ[ℚ] K => e x) (Helpers.cyclotomic_aut_comm n u v)
    exact h
  obtain ⟨A, B, C, D, hA, hB, hC, hD⟩ := exists_integer_elementary_symmetric
    hβ_int g a b hg_ne ha_ne hag_ne hb_ne hbg_ne hba_ne horbit
  have hgalois : ∃ R : ℤ,
      ((β * g β + a β * b β = (R : K)) ∨
       (β * a β + g β * b β = (R : K)) ∨
       (β * b β + g β * a β = (R : K))) ∧
      QuarticCases.resolvent A B C D R = 0 ∧
      QuarticCases.galoisCondition A B C D R = true := by
    by_cases hgg : g (g β) = β
    · by_cases haa : a (a β) = β
      · have hga : g (a β) = b β := by
          rcases horbit (g * a) with h | h | h | h
          · simp only [AlgEquiv.mul_apply] at h
            have : a β = g β := by
              apply g.injective
              rw [hgg]
              exact h
            exact (hag_ne this).elim
          · simp only [AlgEquiv.mul_apply] at h
            exact (ha_ne (g.injective h)).elim
          · simp only [AlgEquiv.mul_apply] at h
            have : g β = β := by
              apply a.injective
              rw [← hcomm g a β]
              exact h
            exact (hg_ne this).elim
          · exact h
        obtain ⟨R, hR, hres, hgal⟩ := v4_galois_data hβ_int g a b hcomm hgg haa hga
          hg_ne ha_ne hag_ne hb_ne hbg_ne hba_ne horbit A B C D hA hB hC hD
        exact ⟨R, Or.inl hR, hres, hgal⟩
      · have haa_g : a (a β) = g β := by
          rcases horbit (a * a) with h | h | h | h
          · exact (haa h).elim
          · exact h
          · simp only [AlgEquiv.mul_apply] at h
            exact (ha_ne (a.injective h)).elim
          · simp only [AlgEquiv.mul_apply] at h
            have habsurd : False := by
              rcases horbit (a * g) with hag | hag | hag | hag
              · simp only [AlgEquiv.mul_apply] at hag
                have : a β = g β := by
                  apply g.injective
                  rw [hgg, ← hcomm a g β]
                  exact hag
                exact hag_ne this
              · simp only [AlgEquiv.mul_apply] at hag
                have : a β = β := by
                  apply g.injective
                  rw [← hcomm a g β]
                  exact hag
                exact ha_ne this
              · simp only [AlgEquiv.mul_apply] at hag
                exact hg_ne (a.injective hag)
              · simp only [AlgEquiv.mul_apply] at hag
                exact hag_ne (a.injective (h.trans hag.symm))
            exact habsurd.elim
        have ha3 : a (g β) = b β := by
          rcases horbit (a * g) with h | h | h | h
          · simp only [AlgEquiv.mul_apply] at h
            have hga0 : g (a β) = β := by rw [← hcomm a g β]; exact h
            have : a β = g β := by
              apply g.injective
              rw [hgg]
              exact hga0
            exact (hag_ne this).elim
          · simp only [AlgEquiv.mul_apply] at h
            have : a β = β := by
              apply g.injective
              rw [← hcomm a g β]
              exact h
            exact (ha_ne this).elim
          · simp only [AlgEquiv.mul_apply] at h
            exact (hg_ne (a.injective h)).elim
          · exact h
        have ha4 : a (b β) = β := by
          rw [← ha3]
          calc
            a (a (g β)) = a (g (a β)) := congrArg a (hcomm a g β)
            _ = g (a (a β)) := hcomm a g (a β)
            _ = g (g β) := by rw [haa_g]
            _ = β := hgg
        have ha4cycle : a (a (a (a β))) = β := by rw [haa_g, ha3, ha4]
        have hcycorbit (d : K ≃ₐ[ℚ] K) :
            d β = β ∨ d β = a β ∨ d β = a (a β) ∨ d β = a (a (a β)) := by
          rcases horbit d with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl (by rwa [haa_g])))
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr (by rwa [haa_g, ha3])))
        have hA' : β + a β + a (a β) + a (a (a β)) = (A : K) := by
          rw [haa_g, ha3]
          linear_combination hA
        have hB' : β * a β + β * a (a β) + β * a (a (a β)) +
            a β * a (a β) + a β * a (a (a β)) + a (a β) * a (a (a β)) = (B : K) := by
          rw [haa_g, ha3]
          linear_combination hB
        have hC' : β * a β * a (a β) + β * a β * a (a (a β)) +
            β * a (a β) * a (a (a β)) + a β * a (a β) * a (a (a β)) = (C : K) := by
          rw [haa_g, ha3]
          linear_combination hC
        have hD' : β * a β * a (a β) * a (a (a β)) = (D : K) := by
          rw [haa_g, ha3]
          linear_combination hD
        obtain ⟨R, hR, hres, hgal⟩ := cyclic_galois_data hβ_int hβ_real ι a hcomm ha4cycle
          ha_ne (by simpa [haa_g] using hg_ne) (by simpa [haa_g, ha3] using hb_ne)
          (by simpa [haa_g] using hag_ne.symm) (by simpa [haa_g, ha3] using hba_ne)
          (by simpa [haa_g, ha3] using hbg_ne) hcycorbit A B C D hA' hB' hC' hD'
        exact ⟨R, Or.inl (by simpa [haa_g, ha3] using hR), hres, hgal⟩
    · have hgg_ne_g : g (g β) ≠ g β := by
        intro h
        exact hg_ne (g.injective h)
      rcases horbit (g * g) with hg2 | hg2 | hg2 | hg2
      · simp only [AlgEquiv.mul_apply] at hg2
        exact (hgg hg2).elim
      · simp only [AlgEquiv.mul_apply] at hg2
        exact (hgg_ne_g hg2).elim
      · simp only [AlgEquiv.mul_apply] at hg2
        have hg3 : g (a β) = b β := by
          rcases horbit (g * a) with h | h | h | h
          · simp only [AlgEquiv.mul_apply] at h
            have hgbfix : g (b β) = b β := by
              rcases horbit (g * b) with hb | hb | hb | hb
              · simp only [AlgEquiv.mul_apply] at hb
                exact (hba_ne (g.injective (by rw [h, hb]))).elim
              · simp only [AlgEquiv.mul_apply] at hb
                exact (hb_ne (g.injective hb)).elim
              · simp only [AlgEquiv.mul_apply] at hb
                exact (hbg_ne (g.injective (by rw [hg2]; exact hb))).elim
              · exact hb
            have : g β = β := by
              apply b.injective
              rw [← hcomm g b β, hgbfix]
            exact (hg_ne this).elim
          · simp only [AlgEquiv.mul_apply] at h
            exact (ha_ne (g.injective h)).elim
          · simp only [AlgEquiv.mul_apply] at h
            exact (hg_ne (a.injective (by rw [← hcomm g a β]; exact h))).elim
          · exact h
        have hg4 : g (b β) = β := by
          rcases horbit (g * b) with h | h | h | h
          · exact h
          · simp only [AlgEquiv.mul_apply] at h
            exact (hb_ne (g.injective h)).elim
          · simp only [AlgEquiv.mul_apply] at h
            exact (hbg_ne (g.injective (by rw [hg2]; exact h))).elim
          · simp only [AlgEquiv.mul_apply] at h
            have : g β = β := by
              apply b.injective
              rw [← hcomm g b β]
              exact h
            exact (hg_ne this).elim
        have hg4cycle : g (g (g (g β))) = β := by rw [hg2, hg3, hg4]
        have hcycorbit (d : K ≃ₐ[ℚ] K) :
            d β = β ∨ d β = g β ∨ d β = g (g β) ∨ d β = g (g (g β)) := by
          simpa [hg2, hg3] using horbit d
        obtain ⟨R, hR, hres, hgal⟩ := cyclic_galois_data hβ_int hβ_real ι g hcomm hg4cycle
          hg_ne (by simpa [hg2] using ha_ne) (by simpa [hg2, hg3] using hb_ne)
          (by simpa [hg2] using hag_ne) (by simpa [hg2, hg3] using hbg_ne)
          (by simpa [hg2, hg3] using hba_ne) hcycorbit A B C D
          (by simpa [hg2, hg3] using hA) (by simpa [hg2, hg3] using hB)
          (by simpa [hg2, hg3] using hC) (by simpa [hg2, hg3] using hD)
        exact ⟨R, Or.inr (Or.inl (by simpa [hg2, hg3] using hR)), hres, hgal⟩
      · simp only [AlgEquiv.mul_apply] at hg2
        have hg3 : g (b β) = a β := by
          rcases horbit (g * b) with h | h | h | h
          · simp only [AlgEquiv.mul_apply] at h
            have hgafix : g (a β) = a β := by
              rcases horbit (g * a) with ha | ha | ha | ha
              · simp only [AlgEquiv.mul_apply] at ha
                exact (hba_ne (g.injective (by rw [h, ha]))).elim
              · simp only [AlgEquiv.mul_apply] at ha
                exact (ha_ne (g.injective ha)).elim
              · exact ha
              · simp only [AlgEquiv.mul_apply] at ha
                exact (hag_ne (g.injective (by rw [hg2]; exact ha))).elim
            have : g β = β := by
              apply a.injective
              rw [← hcomm g a β, hgafix]
            exact (hg_ne this).elim
          · simp only [AlgEquiv.mul_apply] at h
            exact (hb_ne (g.injective h)).elim
          · exact h
          · simp only [AlgEquiv.mul_apply] at h
            have : g β = β := by
              apply b.injective
              rw [← hcomm g b β]
              exact h
            exact (hg_ne this).elim
        have hg4 : g (a β) = β := by
          rcases horbit (g * a) with h | h | h | h
          · exact h
          · simp only [AlgEquiv.mul_apply] at h
            exact (ha_ne (g.injective h)).elim
          · simp only [AlgEquiv.mul_apply] at h
            have : g β = β := by
              apply a.injective
              rw [← hcomm g a β]
              exact h
            exact (hg_ne this).elim
          · simp only [AlgEquiv.mul_apply] at h
            exact (hag_ne (g.injective (by rw [hg2]; exact h))).elim
        have hg4cycle : g (g (g (g β))) = β := by rw [hg2, hg3, hg4]
        have hcycorbit (d : K ≃ₐ[ℚ] K) :
            d β = β ∨ d β = g β ∨ d β = g (g β) ∨ d β = g (g (g β)) := by
          rcases horbit d with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr (by simpa [hg2, hg3] using h)))
          · exact Or.inr (Or.inr (Or.inl (by rwa [hg2])))
        obtain ⟨R, hR, hres, hgal⟩ := cyclic_galois_data hβ_int hβ_real ι g hcomm hg4cycle
          hg_ne (by simpa [hg2] using hb_ne) (by simpa [hg2, hg3] using ha_ne)
          (by simpa [hg2] using hbg_ne) (by simpa [hg2, hg3] using hag_ne)
          (by simpa [hg2, hg3] using hba_ne.symm) hcycorbit A B C D
          (by rw [hg2, hg3]; linear_combination hA)
          (by rw [hg2, hg3]; linear_combination hB)
          (by rw [hg2, hg3]; linear_combination hC)
          (by rw [hg2, hg3]; linear_combination hD)
        exact ⟨R, Or.inr (Or.inr (by simpa [hg2, hg3] using hR)), hres, hgal⟩
  let x : ℝ := (ι β).re
  let y : ℝ := (ι (g β)).re
  let z : ℝ := (ι (a β)).re
  let w : ℝ := (ι (b β)).re
  change 1 < x at hpos
  change y < -1 at hneg
  have hreal (d : K ≃ₐ[ℚ] K) : ι (d β) = (((ι (d β)).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield
        hβ_real (ι.comp d.toRingHom)
  have hreal_one : ι β = ((x : ℝ) : ℂ) := by simpa [x] using hreal 1
  have hreal_g : ι (g β) = ((y : ℝ) : ℂ) := by simpa [y] using hreal g
  have hreal_a : ι (a β) = ((z : ℝ) : ℂ) := by simpa [z] using hreal a
  have hreal_b : ι (b β) = ((w : ℝ) : ℂ) := by simpa [w] using hreal b
  have habs (d : K ≃ₐ[ℚ] K) : |(ι (d β)).re| < (76 : ℝ) / 33 := by
    have hn := Helpers.embedding_norm_lt_of_house_lt hβ_bounds.2 (ι.comp d.toRingHom)
    change ‖ι (d β)‖ < (76 : ℝ) / 33 at hn
    rw [hreal d, Complex.norm_real, Real.norm_eq_abs] at hn
    exact hn
  have hxabs : |x| < (76 : ℝ) / 33 := by simpa [x] using habs 1
  have hyabs : |y| < (76 : ℝ) / 33 := by simpa [y] using habs g
  have hzabs : |z| < (76 : ℝ) / 33 := by simpa [z] using habs a
  have hwabs : |w| < (76 : ℝ) / 33 := by simpa [w] using habs b
  have hsum : x + y + z + w = (A : ℝ) := by
    have h := congrArg Complex.re (congrArg ι hA)
    simp only [map_add, map_intCast] at h
    rw [hreal_one, hreal_g, hreal_a, hreal_b] at h
    simpa [x, y, z, w] using h
  have hpair : x * y + x * z + x * w + y * z + y * w + z * w = (B : ℝ) := by
    have h := congrArg Complex.re (congrArg ι hB)
    simp only [map_add, map_mul, map_intCast] at h
    rw [hreal_one, hreal_g, hreal_a, hreal_b] at h
    norm_num at h ⊢
    exact h
  have htriple : x * y * z + x * y * w + x * z * w + y * z * w = (C : ℝ) := by
    have h := congrArg Complex.re (congrArg ι hC)
    simp only [map_add, map_mul, map_intCast] at h
    rw [hreal_one, hreal_g, hreal_a, hreal_b] at h
    norm_num at h ⊢
    exact h
  have hprod : x * y * z * w = (D : ℝ) := by
    have h := congrArg Complex.re (congrArg ι hD)
    simp only [map_mul, map_intCast] at h
    rw [hreal_one, hreal_g, hreal_a, hreal_b] at h
    norm_num at h ⊢
    exact h
  have hhouse : 2 < x ∨ y < -2 := by
    obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
      (fun σ : K →+* ℂ => ‖σ β‖₊)
    have hhouseσ : house β = ‖σ β‖ := by rw [NumberField.house_eq_sup', hσ]; rfl
    obtain ⟨d, hd⟩ := Helpers.exists_aut_comp_eq_embedding n ι σ
    have hσβ : σ β = ι (d β) := by
      have := DFunLike.congr_fun hd β
      exact this.symm
    have habsβ : 2 < |(ι (d β)).re| := by
      rw [hhouseσ, hσβ, hreal d, Complex.norm_real, Real.norm_eq_abs] at hβ_bounds
      exact hβ_bounds.1
    rcases lt_or_ge (ι (d β)).re 0 with hdneg | hdnonneg
    · right
      rw [abs_of_neg hdneg] at habsβ
      have := hmin d
      change y ≤ (ι (d β)).re at this
      linarith
    · left
      rw [abs_of_nonneg hdnonneg] at habsβ
      have := hmax d
      change (ι (d β)).re ≤ x at this
      linarith
  obtain ⟨R, hRpair, hres, hgal⟩ := hgalois
  have hmul_abs (p q : ℝ) (hp : |p| < (76 : ℝ) / 33) (hq : |q| < (76 : ℝ) / 33) :
      |p * q| < ((76 : ℝ) / 33) ^ 2 := by
    rw [abs_mul, pow_two]
    gcongr
  have hRreal :
      x * y + z * w = (R : ℝ) ∨ x * z + y * w = (R : ℝ) ∨
        x * w + y * z = (R : ℝ) := by
    rcases hRpair with hR | hR | hR
    · left
      have h := congrArg Complex.re (congrArg ι hR)
      simp only [map_add, map_mul, map_intCast] at h
      rw [hreal_one, hreal_g, hreal_a, hreal_b] at h
      norm_num at h ⊢
      exact h
    · right; left
      have h := congrArg Complex.re (congrArg ι hR)
      simp only [map_add, map_mul, map_intCast] at h
      rw [hreal_one, hreal_g, hreal_a, hreal_b] at h
      norm_num at h ⊢
      exact h
    · right; right
      have h := congrArg Complex.re (congrArg ι hR)
      simp only [map_add, map_mul, map_intCast] at h
      rw [hreal_one, hreal_g, hreal_a, hreal_b] at h
      norm_num at h ⊢
      exact h
  have hRbounds : (-10 : ℤ) ≤ R ∧ R ≤ 10 := by
    have hxy := hmul_abs x y hxabs hyabs
    have hxz := hmul_abs x z hxabs hzabs
    have hxw := hmul_abs x w hxabs hwabs
    have hyz := hmul_abs y z hyabs hzabs
    have hyw := hmul_abs y w hyabs hwabs
    have hzw := hmul_abs z w hzabs hwabs
    have hloR : (-11 : ℝ) < R := by
      rcases hRreal with h | h | h
      · rw [← h]; nlinarith [neg_le_abs (x * y), neg_le_abs (z * w),
          show 2 * ((76 : ℝ) / 33) ^ 2 < 11 by norm_num]
      · rw [← h]; nlinarith [neg_le_abs (x * z), neg_le_abs (y * w),
          show 2 * ((76 : ℝ) / 33) ^ 2 < 11 by norm_num]
      · rw [← h]; nlinarith [neg_le_abs (x * w), neg_le_abs (y * z),
          show 2 * ((76 : ℝ) / 33) ^ 2 < 11 by norm_num]
    have hhiR : (R : ℝ) < 11 := by
      rcases hRreal with h | h | h
      · rw [← h]; nlinarith [le_abs_self (x * y), le_abs_self (z * w),
          show 2 * ((76 : ℝ) / 33) ^ 2 < 11 by norm_num]
      · rw [← h]; nlinarith [le_abs_self (x * z), le_abs_self (y * w),
          show 2 * ((76 : ℝ) / 33) ^ 2 < 11 by norm_num]
      · rw [← h]; nlinarith [le_abs_self (x * w), le_abs_self (y * z),
          show 2 * ((76 : ℝ) / 33) ^ 2 < 11 by norm_num]
    have hloZ : (-11 : ℤ) < R := by exact_mod_cast hloR
    have hhiZ : R < (11 : ℤ) := by exact_mod_cast hhiR
    omega
  have hexceptional := QuarticCases.exceptional_of_root_data A B C D R x y z w
    hsum hpair htriple hprod hxabs hyabs hzabs hwabs hpos hneg hhouse
    hRbounds.1 hRbounds.2 hres hgal
  have hpoly : β ^ 4 - (A : K) * β ^ 3 + (B : K) * β ^ 2 - (C : K) * β + D = 0 := by
    rw [← hA, ← hB, ← hC, ← hD]
    ring
  have no_quadratic (p q : ℤ) (hβq : β ^ 2 + (p : K) * β + q = 0) : False := by
    have hgq : (g β) ^ 2 + (p : K) * g β + q = 0 := by
      have h := congrArg g hβq
      simpa only [map_add, map_mul, map_pow, map_zero, map_intCast] using h
    have haq : (a β) ^ 2 + (p : K) * a β + q = 0 := by
      have h := congrArg a hβq
      simpa only [map_add, map_mul, map_pow, map_zero, map_intCast] using h
    exact quadratic_three_distinct_contradiction (p : K) (q : K) hβq hgq haq
      hg_ne.symm ha_ne.symm hag_ne.symm
  rcases hexceptional with h | h | h | h | h
  · norm_num at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    left
    apply PolynomialCases.house_eq_first_candidate_of_quartic_eq_zero hβ_real
    · linear_combination hpoly
    · exact hβ_bounds.1
  · norm_num at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl
      (Reductions.house_eq_fourth_candidate_of_quartic_eq_two hβ_real
        (by linear_combination hpoly) hβ_bounds.1))))
  · norm_num at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hfactor : (β ^ 2 + β - 1) * (β ^ 2 - 5) = 0 := by
      linear_combination hpoly
    rcases mul_eq_zero.mp hfactor with hq | hq
    · exact (no_quadratic 1 (-1) (by linear_combination hq)).elim
    · exact (no_quadratic 0 (-5) (by linear_combination hq)).elim
  · norm_num at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hfactor : (β ^ 2 + β - 3) * (β ^ 2 - β - 3) = 0 := by
      linear_combination hpoly
    rcases mul_eq_zero.mp hfactor with hq | hq
    · exact (no_quadratic 1 (-3) (by linear_combination hq)).elim
    · exact (no_quadratic (-1) (-3) (by linear_combination hq)).elim
  · norm_num at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    have hfactor : (β ^ 2 - β - 1) * (β ^ 2 - 5) = 0 := by
      linear_combination hpoly
    rcases mul_eq_zero.mp hfactor with hq | hq
    · exact (no_quadratic (-1) (-1) (by linear_combination hq)).elim
    · exact (no_quadratic 0 (-5) (by linear_combination hq)).elim

end Submission.QuarticOrbit
