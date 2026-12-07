/-
Adapted from: here:o084
Finite physical shear coding developed by session x0308.
-/
import Mathlib

namespace Submission.Lib.BR3PreparedPrecision

/- The shifted-grid convention follows local LOT o149 x0543,
LocalStrip/Geometry.lean at1571af4d (it credits o150 x0547 54d5076d).
The finite shear code below is new. For coordinates (V0,V1,X0/2,X1/2),
the map is exactly X -> X + lam * V. -/

noncomputable def shearGrid (w : ℝ) (j : Fin 16) (off z : Fin 4 → ℝ) : Fin 4 → ℤ :=
  fun i => ⌊(z i + off i) / w - (j : ℕ) / (16 : ℝ)⌋

noncomputable def shearCoordinates (lam : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![z 0, z 1, z 2 + lam * z 0 / 2, z 3 + lam * z 1 / 2]

noncomputable def shearGridCenter (w : ℝ) (j : Fin 16) (off : Fin 4 → ℝ)
    (P : Fin 4 → ℤ) : Fin 4 → ℝ :=
  fun i => w * ((P i : ℝ) + (j : ℕ) / 16 + 1 / 2) - off i

theorem shearGrid_center_error {w : ℝ} (hw : 0 < w) (j : Fin 16)
    (off z : Fin 4 → ℝ) (i : Fin 4) :
    |z i - shearGridCenter w j off (shearGrid w j off z) i| ≤ w / 2 := by
  have h1 := Int.floor_le ((z i + off i) / w - (j : ℕ) / (16 : ℝ))
  have h2 := Int.lt_floor_add_one ((z i + off i) / w - (j : ℕ) / (16 : ℝ))
  have hdiv : ((z i + off i) / w) * w = z i + off i := div_mul_cancel₀ _ hw.ne'
  have hh1 := mul_le_mul_of_nonneg_right h1 hw.le
  have hh2 := mul_lt_mul_of_pos_right h2 hw
  unfold shearGridCenter shearGrid
  apply abs_le.mpr
  constructor <;> nlinarith only [hh1, hh2, hdiv]

theorem shearCoordinates_error {w lam : ℝ} (hw : 0 ≤ w) (hlam : |lam| ≤ 1)
    (z c : Fin 4 → ℝ) (herr : ∀ i, |z i - c i| ≤ w / 2) (i : Fin 4) :
    |shearCoordinates lam z i - shearCoordinates lam c i| ≤ w := by
  have hmul (a : Fin 4) : |lam * (z a - c a) / 2| ≤ w / 4 := by
    have hh := mul_le_mul hlam (herr a) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    rw [abs_div, abs_mul]
    norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hh]
  fin_cases i
  · change |z 0 - c 0| ≤ w
    linarith only [herr 0, hw]
  · change |z 1 - c 1| ≤ w
    linarith only [herr 1, hw]
  · change |(z 2 + lam * z 0 / 2) - (c 2 + lam * c 0 / 2)| ≤ w
    rw [show (z 2 + lam * z 0 / 2) - (c 2 + lam * c 0 / 2) =
      (z 2 - c 2) + lam * (z 0 - c 0) / 2 by ring]
    exact (abs_add_le _ _).trans ((add_le_add (herr 2) (hmul 0)).trans (by linarith))
  · change |(z 3 + lam * z 1 / 2) - (c 3 + lam * c 1 / 2)| ≤ w
    rw [show (z 3 + lam * z 1 / 2) - (c 3 + lam * c 1 / 2) =
      (z 3 - c 3) + lam * (z 1 - c 1) / 2 by ring]
    exact (abs_add_le _ _).trans ((add_le_add (herr 3) (hmul 1)).trans (by linarith))

theorem shearGrid_index_error {w : ℝ} (hw : 0 < w) (j : Fin 16)
    (off x y : Fin 4 → ℝ) (i : Fin 4) (hxy : |x i - y i| ≤ w) :
    |shearGrid w j off x i - shearGrid w j off y i| ≤ (3 : ℤ) := by
  have hdiv : |(x i + off i) / w - (y i + off i) / w| ≤ 1 := by
    rw [← sub_div, show x i + off i - (y i + off i) = x i - y i by ring,
      abs_div, abs_of_pos hw, div_le_iff₀ hw]
    simpa only [one_mul] using hxy
  have h1 := Int.floor_le ((x i + off i) / w - (j : ℕ) / (16 : ℝ))
  have h2 := Int.lt_floor_add_one ((x i + off i) / w - (j : ℕ) / (16 : ℝ))
  have h3 := Int.floor_le ((y i + off i) / w - (j : ℕ) / (16 : ℝ))
  have h4 := Int.lt_floor_add_one ((y i + off i) / w - (j : ℕ) / (16 : ℝ))
  have hh := abs_le.mp hdiv
  have hreal : |((shearGrid w j off x i - shearGrid w j off y i : ℤ) : ℝ)| ≤ 3 := by
    unfold shearGrid
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith only [hh.1, hh.2, h1, h2, h3, h4]
  exact_mod_cast hreal

abbrev ShearCode := Fin 4 → Fin 7

theorem shearCode_card : Fintype.card ShearCode = 7 ^ 4 := by
  simp only [ShearCode, Fintype.card_fun, Fintype.card_fin]

noncomputable def shearGridPrediction (w lam : ℝ) (j : Fin 16) (off : Fin 4 → ℝ)
    (P : Fin 4 → ℤ) : Fin 4 → ℤ :=
  shearGrid w j off (shearCoordinates lam (shearGridCenter w j off P))

noncomputable def shearGridDecode (w lam : ℝ) (j : Fin 16) (off : Fin 4 → ℝ)
    (P : Fin 4 → ℤ) (code : ShearCode) : Fin 4 → ℤ :=
  fun i => shearGridPrediction w lam j off P i + (code i).val - 3

private theorem shear_center_floor {w : ℝ} (hw : w ≠ 0) (a off err : ℝ) (p : ℤ) :
    ⌊((w * ((p : ℝ) + a + 1 / 2) - off + err + off) / w - a)⌋ =
      p + ⌊1 / 2 + err / w⌋ := by
  have heq : (w * ((p : ℝ) + a + 1 / 2) - off + err + off) / w - a =
      (p : ℝ) + (1 / 2 + err / w) := by field_simp; ring
  rw [heq, Int.floor_intCast_add]

theorem shearGridPrediction_formula {w : ℝ} (hw : w ≠ 0) (lam : ℝ) (j : Fin 16)
    (off : Fin 4 → ℝ) (P : Fin 4 → ℤ) :
    shearGridPrediction w lam j off P = ![P 0, P 1,
      P 2 + ⌊1 / 2 + (lam * shearGridCenter w j off P 0 / 2) / w⌋,
      P 3 + ⌊1 / 2 + (lam * shearGridCenter w j off P 1 / 2) / w⌋] := by
  ext i
  fin_cases i
  · change ⌊((w * ((P 0 : ℝ) + (j : ℕ) / 16 + 1 / 2) - off 0 + off 0) / w -
      (j : ℕ) / (16 : ℝ))⌋ = P 0
    have hh := shear_center_floor hw ((j : ℕ) / 16) (off 0) 0 (P 0)
    norm_num at hh
    simpa using hh
  · change ⌊((w * ((P 1 : ℝ) + (j : ℕ) / 16 + 1 / 2) - off 1 + off 1) / w -
      (j : ℕ) / (16 : ℝ))⌋ = P 1
    have hh := shear_center_floor hw ((j : ℕ) / 16) (off 1) 0 (P 1)
    norm_num at hh
    simpa using hh
  · exact shear_center_floor hw ((j : ℕ) / 16) (off 2)
      (lam * shearGridCenter w j off P 0 / 2) (P 2)
  · exact shear_center_floor hw ((j : ℕ) / 16) (off 3)
      (lam * shearGridCenter w j off P 1 / 2) (P 3)

/-- The prediction is triangular: its velocity bins fix the original
velocity bins, after which its position bins fix the original position
bins. No restriction on the shear parameter is needed for injectivity. -/
theorem shearGridPrediction_injective {w : ℝ} (hw : w ≠ 0) (lam : ℝ) (j : Fin 16)
    (off : Fin 4 → ℝ) : Function.Injective (shearGridPrediction w lam j off) := by
  intro P Q h
  rw [shearGridPrediction_formula hw lam j off P,
    shearGridPrediction_formula hw lam j off Q] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  change P 0 = Q 0 at h0
  change P 1 = Q 1 at h1
  change P 2 + ⌊1 / 2 + (lam * shearGridCenter w j off P 0 / 2) / w⌋ =
    Q 2 + ⌊1 / 2 + (lam * shearGridCenter w j off Q 0 / 2) / w⌋ at h2
  change P 3 + ⌊1 / 2 + (lam * shearGridCenter w j off P 1 / 2) / w⌋ =
    Q 3 + ⌊1 / 2 + (lam * shearGridCenter w j off Q 1 / 2) / w⌋ at h3
  have hc0 : shearGridCenter w j off P 0 = shearGridCenter w j off Q 0 := by
    unfold shearGridCenter
    rw [h0]
  have hc1 : shearGridCenter w j off P 1 = shearGridCenter w j off Q 1 := by
    unfold shearGridCenter
    rw [h1]
  rw [hc0] at h2
  rw [hc1] at h3
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact add_right_cancel h2
  · exact add_right_cancel h3

/-- For fixed relative code, the physical label determines the nominal
label exactly. Thus `(geometric localizer, code)` suffices to count key
refinements inside one physical cell. -/
theorem shearGridDecode_injective {w : ℝ} (hw : w ≠ 0) (lam : ℝ) (j : Fin 16)
    (off : Fin 4 → ℝ) (code : ShearCode) :
    Function.Injective (fun P => shearGridDecode w lam j off P code) := by
  intro P Q h
  apply shearGridPrediction_injective hw lam j off
  ext i
  have hh := congrFun h i
  change shearGridPrediction w lam j off P i + (code i).val - 3 =
    shearGridPrediction w lam j off Q i + (code i).val - 3 at hh
  omega

theorem shearGridDecode_with_code_injective {w : ℝ} (hw : w ≠ 0) (lam : ℝ)
    (j : Fin 16) (off : Fin 4 → ℝ) :
    Function.Injective (fun v : (Fin 4 → ℤ) × ShearCode =>
      (shearGridDecode w lam j off v.1 v.2, v.2)) := by
  rintro ⟨P, c⟩ ⟨Q, d⟩ h
  have hc : c = d := congrArg Prod.snd h
  subst d
  exact Prod.ext (shearGridDecode_injective hw lam j off c (congrArg Prod.fst h)) rfl

/-- The physical sheared label is determined by the nominal label and
one of 7^4 relative codes, with no population or coordinate bounds. -/
theorem exists_shearGrid_code {w lam : ℝ} (hw : 0 < w) (hlam : |lam| ≤ 1)
    (j : Fin 16) (off z : Fin 4 → ℝ) :
    ∃ code : ShearCode, shearGridDecode w lam j off (shearGrid w j off z) code =
      shearGrid w j off (shearCoordinates lam z) := by
  classical
  let P := shearGrid w j off z
  let Q := shearGrid w j off (shearCoordinates lam z)
  let pred := shearGridPrediction w lam j off P
  have hnear (i : Fin 4) : |Q i - pred i| ≤ (3 : ℤ) :=
    shearGrid_index_error hw j off _ _ i
      (shearCoordinates_error hw.le hlam z _ (shearGrid_center_error hw j off z) i)
  let code : ShearCode := fun i => ⟨(Q i - pred i + 3).toNat, by
    have hh := abs_le.mp (hnear i)
    omega⟩
  refine ⟨code, funext fun i => ?_⟩
  change pred i + ((Q i - pred i + 3).toNat : ℤ) - 3 = Q i
  have hh := abs_le.mp (hnear i)
  omega

/-- Both the decoding and the finite coding scheme are chosen before
any population of atoms. Only the relative code is appended to a mark. -/
theorem exists_shearGrid_coding {w lam : ℝ} (hw : 0 < w) (hlam : |lam| ≤ 1)
    (j : Fin 16) (off : Fin 4 → ℝ) :
    ∃ encode : (Fin 4 → ℝ) → ShearCode, ∀ z,
      shearGridDecode w lam j off (shearGrid w j off z) (encode z) =
        shearGrid w j off (shearCoordinates lam z) := by
  classical
  exact ⟨fun z => Classical.choose (exists_shearGrid_code hw hlam j off z),
    fun z => Classical.choose_spec (exists_shearGrid_code hw hlam j off z)⟩

noncomputable def shearGridMenu (w lam : ℝ) (j : Fin 16) (off : Fin 4 → ℝ)
    (P : Fin 4 → ℤ) : Finset (Fin 4 → ℤ) := by
  classical
  exact Finset.univ.image (shearGridDecode w lam j off P)

theorem shearGridMenu_card (w lam : ℝ) (j : Fin 16) (off : Fin 4 → ℝ)
    (P : Fin 4 → ℤ) : (shearGridMenu w lam j off P).card ≤ 7 ^ 4 := by
  classical
  exact (Finset.card_image_le).trans_eq (by rw [Finset.card_univ, shearCode_card])

theorem shearGrid_mem_menu {w lam : ℝ} (hw : 0 < w) (hlam : |lam| ≤ 1)
    (j : Fin 16) (off z : Fin 4 → ℝ) :
    shearGrid w j off (shearCoordinates lam z) ∈
      shearGridMenu w lam j off (shearGrid w j off z) := by
  classical
  obtain ⟨code, hcode⟩ := exists_shearGrid_code hw hlam j off z
  rw [← hcode]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ code)

/-- A literal `Fin (7^4)` alphabet and decoder, fixed before all arrays. -/
theorem exists_shearGrid_fin_coding {w lam : ℝ} (hw : 0 < w) (hlam : |lam| ≤ 1)
    (j : Fin 16) (off : Fin 4 → ℝ) :
    ∃ encode : (Fin 4 → ℝ) → Fin (7 ^ 4),
      ∃ decode : (Fin 4 → ℤ) → Fin (7 ^ 4) → (Fin 4 → ℤ), ∀ z,
        decode (shearGrid w j off z) (encode z) =
          shearGrid w j off (shearCoordinates lam z) := by
  classical
  obtain ⟨encode, hencode⟩ := exists_shearGrid_coding hw hlam j off
  let e : ShearCode ≃ Fin (7 ^ 4) :=
    (Fintype.equivFin ShearCode).trans (Equiv.cast (congrArg Fin shearCode_card))
  refine ⟨fun z => e (encode z), fun P code => shearGridDecode w lam j off P (e.symm code), ?_⟩
  intro z
  simp only [Equiv.symm_apply_apply]
  exact hencode z

noncomputable def shearPacketCoordinates (V X : Fin 2 → ℝ) : Fin 4 → ℝ :=
  ![V 0, V 1, X 0 / 2, X 1 / 2]

theorem shearPacketCoordinates_transport (lam : ℝ) (V X : Fin 2 → ℝ) :
    shearCoordinates lam (shearPacketCoordinates V X) =
      shearPacketCoordinates V (fun i => X i + lam * V i) := by
  ext i
  fin_cases i <;> simp [shearCoordinates, shearPacketCoordinates] <;> ring

/-- The requested nominal/physical packet-grid coding for arbitrary
velocity and position coordinates, with the exact half-position grid. -/
theorem exists_packet_shear_fin_coding {w lam : ℝ} (hw : 0 < w) (hlam : |lam| ≤ 1)
    (j : Fin 16) (off : Fin 4 → ℝ) :
    ∃ encode : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin (7 ^ 4),
      ∃ decode : (Fin 4 → ℤ) → Fin (7 ^ 4) → (Fin 4 → ℤ), ∀ V X,
        decode (shearGrid w j off (shearPacketCoordinates V X)) (encode V X) =
          shearGrid w j off (shearPacketCoordinates V (fun i => X i + lam * V i)) := by
  obtain ⟨encode, decode, hcode⟩ := exists_shearGrid_fin_coding hw hlam j off
  exact ⟨fun V X => encode (shearPacketCoordinates V X), decode,
    fun V X => (hcode (shearPacketCoordinates V X)).trans
      (congrArg (shearGrid w j off) (shearPacketCoordinates_transport lam V X))⟩

/-- The literal packet code can also be chosen with an injective
decoder in the nominal cell for EVERY fixed code. -/
theorem exists_packet_shear_fin_coding_injective {w lam : ℝ} (hw : 0 < w)
    (hlam : |lam| ≤ 1) (j : Fin 16) (off : Fin 4 → ℝ) :
    ∃ encode : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin (7 ^ 4),
      ∃ decode : (Fin 4 → ℤ) → Fin (7 ^ 4) → (Fin 4 → ℤ),
        (∀ code, Function.Injective (fun P => decode P code)) ∧ ∀ V X,
        decode (shearGrid w j off (shearPacketCoordinates V X)) (encode V X) =
          shearGrid w j off (shearPacketCoordinates V (fun i => X i + lam * V i)) := by
  classical
  obtain ⟨encode, hencode⟩ := exists_shearGrid_coding hw hlam j off
  let e : ShearCode ≃ Fin (7 ^ 4) :=
    (Fintype.equivFin ShearCode).trans (Equiv.cast (congrArg Fin shearCode_card))
  refine ⟨fun V X => e (encode (shearPacketCoordinates V X)),
    fun P code => shearGridDecode w lam j off P (e.symm code),
    fun code => shearGridDecode_injective hw.ne' lam j off (e.symm code), ?_⟩
  intro V X
  simp only [Equiv.symm_apply_apply]
  exact (hencode (shearPacketCoordinates V X)).trans
    (congrArg (shearGrid w j off) (shearPacketCoordinates_transport lam V X))

/-- Affine localizer coordinates use the SAME finite code after the
reference-time change. Normalize the absolute source coordinates before
applying the shear; this includes the transported velocity origin.
All origins and scales precede the arbitrary root coordinates. -/
theorem exists_affine_packet_shear_coding {w sr sv dt : ℝ} (hw : 0 < w)
    (hsr : 0 < sr) (hsv : 0 < sv) (hdt : |dt| ≤ sr) (j : Fin 16)
    (V₀ X₀ : Fin 2 → ℝ) :
    ∃ encode : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin (7 ^ 4),
      ∃ decode : (Fin 4 → ℤ) → Fin (7 ^ 4) → (Fin 4 → ℤ),
        (∀ code, Function.Injective (fun P => decode P code)) ∧ ∀ v x,
        decode (shearGrid w j
          (shearPacketCoordinates (fun i => V₀ i / sv) (fun i => X₀ i / (sr * sv)))
          (shearPacketCoordinates v x)) (encode v x) =
        shearGrid w j 0 (shearPacketCoordinates
          (fun i => (V₀ i + sv * v i) / sv)
          (fun i => (X₀ i + sr * sv * x i + dt * (V₀ i + sv * v i)) / (sr * sv))) := by
  have hlam : |dt / sr| ≤ 1 := by
    rw [abs_div, abs_of_pos hsr, div_le_iff₀ hsr]
    simpa only [one_mul] using hdt
  obtain ⟨encode, decode, hinj, hcode⟩ :=
    exists_packet_shear_fin_coding_injective hw hlam j 0
  let Vabs (v : Fin 2 → ℝ) : Fin 2 → ℝ := fun i => v i + V₀ i / sv
  let Xabs (x : Fin 2 → ℝ) : Fin 2 → ℝ := fun i => x i + X₀ i / (sr * sv)
  refine ⟨fun v x => encode (Vabs v) (Xabs x), decode, hinj, ?_⟩
  intro v x
  have hP : shearGrid w j
      (shearPacketCoordinates (fun i => V₀ i / sv) (fun i => X₀ i / (sr * sv)))
      (shearPacketCoordinates v x) =
        shearGrid w j 0 (shearPacketCoordinates (Vabs v) (Xabs x)) := by
    ext i
    have hc : shearPacketCoordinates v x i +
        shearPacketCoordinates (fun i => V₀ i / sv) (fun i => X₀ i / (sr * sv)) i =
          shearPacketCoordinates (Vabs v) (Xabs x) i := by
      fin_cases i <;> simp [shearPacketCoordinates, Vabs, Xabs] <;> ring
    unfold shearGrid
    simp only [Pi.zero_apply, add_zero]
    rw [hc]
  rw [hP]
  refine (hcode (Vabs v) (Xabs x)).trans ?_
  have hv : Vabs v = fun i => (V₀ i + sv * v i) / sv := by
    funext i
    dsimp only [Vabs]
    field_simp
    ring
  have hx : (fun i => Xabs x i + (dt / sr) * Vabs v i) =
      (fun i => (X₀ i + sr * sv * x i + dt * (V₀ i + sv * v i)) / (sr * sv)) := by
    funext i
    dsimp only [Xabs, Vabs]
    field_simp
    ring
  rw [hx, hv]



/-- A fixed finite relative code compares two independently shifted grids
whenever the map moves every nominal cell by at most one physical mesh.
All scales, shifts, offsets and the map precede the arbitrary point. -/
theorem exists_grid_relative_fin_coding {wn wp : ℝ} (hwn : 0 < wn) (hwp : 0 < wp)
    (jn jp : Fin 16) (on op : Fin 4 → ℝ) (F : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (hF : ∀ z c, (∀ i, |z i - c i| ≤ wn / 2) →
      ∀ i, |F z i - F c i| ≤ wp) :
    ∃ encode : (Fin 4 → ℝ) → Fin (7 ^ 4),
      ∃ decode : (Fin 4 → ℤ) → Fin (7 ^ 4) → (Fin 4 → ℤ), ∀ z,
        decode (shearGrid wn jn on z) (encode z) = shearGrid wp jp op (F z) := by
  classical
  let pred := fun P => shearGrid wp jp op (F (shearGridCenter wn jn on P))
  let dec := fun (P : Fin 4 → ℤ) (code : ShearCode) =>
    fun i => pred P i + (code i).val - 3
  have hc (z : Fin 4 → ℝ) :
      ∃ code : ShearCode, dec (shearGrid wn jn on z) code = shearGrid wp jp op (F z) := by
    let P := shearGrid wn jn on z
    let Q := shearGrid wp jp op (F z)
    have hnear (i : Fin 4) : |Q i - pred P i| ≤ (3 : ℤ) :=
      shearGrid_index_error hwp jp op _ _ i
        (hF z _ (shearGrid_center_error hwn jn on z) i)
    let code : ShearCode := fun i => ⟨(Q i - pred P i + 3).toNat, by
      have hh := abs_le.mp (hnear i)
      omega⟩
    refine ⟨code, funext fun i => ?_⟩
    change pred P i + ((Q i - pred P i + 3).toNat : ℤ) - 3 = Q i
    have hh := abs_le.mp (hnear i)
    omega
  let e : ShearCode ≃ Fin (7 ^ 4) :=
    (Fintype.equivFin ShearCode).trans (Equiv.cast (congrArg Fin shearCode_card))
  refine ⟨fun z => e (Classical.choose (hc z)), fun P code => dec P (e.symm code), ?_⟩
  intro z
  simp only [Equiv.symm_apply_apply]
  exact Classical.choose_spec (hc z)

/-- A physical grid may be coarser and use an unrelated shift and offset.
Its relative shear code still has exactly the same finite alphabet. -/
theorem exists_shearGrid_fin_coding_between_meshes {wn wp lam : ℝ}
    (hwn : 0 < wn) (hmesh : wn ≤ wp) (hlam : |lam| ≤ 1)
    (jn jp : Fin 16) (on op : Fin 4 → ℝ) :
    ∃ encode : (Fin 4 → ℝ) → Fin (7 ^ 4),
      ∃ decode : (Fin 4 → ℤ) → Fin (7 ^ 4) → (Fin 4 → ℤ), ∀ z,
        decode (shearGrid wn jn on z) (encode z) =
          shearGrid wp jp op (shearCoordinates lam z) := by
  apply exists_grid_relative_fin_coding hwn (hwn.trans_le hmesh) jn jp on op
    (shearCoordinates lam)
  intro z c herr i
  exact (shearCoordinates_error hwn.le hlam z c herr i).trans hmesh

/-- Nominal and physical packet grids with different meshes, shifts and
offsets are related by one universal finite code, before any population. -/
theorem exists_packet_shear_fin_coding_between_meshes {wn wp lam : ℝ}
    (hwn : 0 < wn) (hmesh : wn ≤ wp) (hlam : |lam| ≤ 1)
    (jn jp : Fin 16) (on op : Fin 4 → ℝ) :
    ∃ encode : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin (7 ^ 4),
      ∃ decode : (Fin 4 → ℤ) → Fin (7 ^ 4) → (Fin 4 → ℤ), ∀ V X,
        decode (shearGrid wn jn on (shearPacketCoordinates V X)) (encode V X) =
          shearGrid wp jp op (shearPacketCoordinates V (fun i => X i + lam * V i)) := by
  obtain ⟨encode, decode, hcode⟩ :=
    exists_shearGrid_fin_coding_between_meshes hwn hmesh hlam jn jp on op
  exact ⟨fun V X => encode (shearPacketCoordinates V X), decode,
    fun V X => (hcode (shearPacketCoordinates V X)).trans
      (congrArg (shearGrid wp jp op) (shearPacketCoordinates_transport lam V X))⟩

/-- Affine localizer coordinates use the SAME finite code after the
reference-time change between distinct grids. Normalize the absolute source coordinates before
applying the shear; this includes the transported velocity origin.
All origins and scales precede the arbitrary root coordinates. -/
theorem exists_affine_packet_shear_coding_between_meshes {wn wp sr sv dt : ℝ}
    (hwn : 0 < wn) (hmesh : wn ≤ wp)
    (hsr : 0 < sr) (hsv : 0 < sv) (hdt : |dt| ≤ sr) (jn jp : Fin 16)
    (V₀ X₀ : Fin 2 → ℝ) :
    ∃ encode : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin (7 ^ 4),
      ∃ decode : (Fin 4 → ℤ) → Fin (7 ^ 4) → (Fin 4 → ℤ),
        ∀ v x,
        decode (shearGrid wn jn
          (shearPacketCoordinates (fun i => V₀ i / sv) (fun i => X₀ i / (sr * sv)))
          (shearPacketCoordinates v x)) (encode v x) =
        shearGrid wp jp 0 (shearPacketCoordinates
          (fun i => (V₀ i + sv * v i) / sv)
          (fun i => (X₀ i + sr * sv * x i + dt * (V₀ i + sv * v i)) / (sr * sv))) := by
  have hlam : |dt / sr| ≤ 1 := by
    rw [abs_div, abs_of_pos hsr, div_le_iff₀ hsr]
    simpa only [one_mul] using hdt
  obtain ⟨encode, decode, hcode⟩ :=
    exists_packet_shear_fin_coding_between_meshes hwn hmesh hlam jn jp 0 0
  let Vabs (v : Fin 2 → ℝ) : Fin 2 → ℝ := fun i => v i + V₀ i / sv
  let Xabs (x : Fin 2 → ℝ) : Fin 2 → ℝ := fun i => x i + X₀ i / (sr * sv)
  refine ⟨fun v x => encode (Vabs v) (Xabs x), decode, ?_⟩
  intro v x
  have hP : shearGrid wn jn
      (shearPacketCoordinates (fun i => V₀ i / sv) (fun i => X₀ i / (sr * sv)))
      (shearPacketCoordinates v x) =
        shearGrid wn jn 0 (shearPacketCoordinates (Vabs v) (Xabs x)) := by
    ext i
    have hc : shearPacketCoordinates v x i +
        shearPacketCoordinates (fun i => V₀ i / sv) (fun i => X₀ i / (sr * sv)) i =
          shearPacketCoordinates (Vabs v) (Xabs x) i := by
      fin_cases i <;> simp [shearPacketCoordinates, Vabs, Xabs] <;> ring
    unfold shearGrid
    simp only [Pi.zero_apply, add_zero]
    rw [hc]
  rw [hP]
  refine (hcode (Vabs v) (Xabs x)).trans ?_
  have hv : Vabs v = fun i => (V₀ i + sv * v i) / sv := by
    funext i
    dsimp only [Vabs]
    field_simp
    ring
  have hx : (fun i => Xabs x i + (dt / sr) * Vabs v i) =
      (fun i => (X₀ i + sr * sv * x i + dt * (V₀ i + sv * v i)) / (sr * sv)) := by
    funext i
    dsimp only [Xabs, Vabs]
    field_simp
    ring
  rw [hx, hv]



end Submission.Lib.BR3PreparedPrecision
