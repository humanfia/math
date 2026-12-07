import Submission.FaceLattice
import Submission.PanelUniqueness

noncomputable section

namespace Submission.PanelExistence

open LeanEval.Geometry.SchlafliClassification
open Submission.FaceLattice
open Submission.FlagPanels
open Submission.PanelUniqueness
open Submission.PolytopeFaces

/-- A proper subface misses one of the vertices of the larger face. -/
theorem exists_faceVertex_not_mem_of_ssubset {d : ℕ}
    (P : ConvexPolytope d) {B C : Set (E d)}
    (hB : P.IsFace B) (hC : P.IsFace C) (hBC : B ⊂ C) :
    ∃ v, v ∈ faceVertices P C ∧ v ∉ B := by
  classical
  by_contra h
  push Not at h
  obtain ⟨x, hxC, hxB⟩ := Set.exists_of_ssubset hBC
  apply hxB
  rw [exposedFace_eq_convexHull_faceVertices P hC.1 hC.2] at hxC
  exact
    convexHull_min h
      (hB.1.convex
        (convex_convexHull ℝ (P.vertices : Set (E d))))
      hxC

/-- Between two faces whose dimensions differ by two, every intervening
face has a second intervening face on the other side.  The new face is
obtained at the first critical perturbation of the two exposing
functionals, with the critical coefficient chosen over the finite
vertex set of the outer face. -/
theorem alternate_middle_face {d : ℕ}
    (P : ConvexPolytope d) {A B C : Set (E d)}
    (hA : P.IsFace A) (hB : P.IsFace B) (hC : P.IsFace C)
    (hAB : A ⊂ B) (hBC : B ⊂ C)
    (hdimAB :
      ConvexPolytope.faceDim B =
        ConvexPolytope.faceDim A + 1)
    (hdimBC :
      ConvexPolytope.faceDim C =
        ConvexPolytope.faceDim B + 1) :
    ∃ D : Set (E d),
      P.IsFace D ∧
        A ⊂ D ∧ D ⊂ C ∧
        ConvexPolytope.faceDim D =
          ConvexPolytope.faceDim B ∧
        D ≠ B := by
  classical
  obtain ⟨u, huA⟩ := hA.2
  have huB : u ∈ B := hAB.1 huA
  have huC : u ∈ C := hBC.1 huB
  have hAC : IsExposed ℝ C A :=
    hA.1.mono hC.1.subset (hAB.1.trans hBC.1)
  have hBCexposed : IsExposed ℝ C B :=
    hB.1.mono hC.1.subset hBC.1
  obtain ⟨l, hl⟩ := hAC ⟨u, huA⟩
  obtain ⟨g, hg⟩ := hBCexposed ⟨u, huB⟩
  have huL :
      u ∈ {x ∈ C | ∀ y ∈ C, l y ≤ l x} := by
    rw [← hl]
    exact huA
  have huG :
      u ∈ {x ∈ C | ∀ y ∈ C, g y ≤ g x} := by
    rw [← hg]
    exact huB
  have hl_le (x : E d) (hxC : x ∈ C) :
      l x ≤ l u :=
    huL.2 x hxC
  have hg_le (x : E d) (hxC : x ∈ C) :
      g x ≤ g u :=
    huG.2 x hxC
  have hl_eq (x : E d) (hxA : x ∈ A) :
      l x = l u := by
    have hxL :
        x ∈ {y ∈ C | ∀ z ∈ C, l z ≤ l y} := by
      rw [← hl]
      exact hxA
    exact le_antisymm (hl_le x (hAB.1.trans hBC.1 hxA))
      (hxL.2 u huC)
  have hg_eq (x : E d) (hxB : x ∈ B) :
      g x = g u := by
    have hxG :
        x ∈ {y ∈ C | ∀ z ∈ C, g z ≤ g y} := by
      rw [← hg]
      exact hxB
    exact le_antisymm (hg_le x (hBC.1 hxB))
      (hxG.2 u huC)
  have hl_lt (x : E d) (hxC : x ∈ C) (hxA : x ∉ A) :
      l x < l u := by
    have hle := hl_le x hxC
    apply lt_of_le_of_ne hle
    intro heq
    apply hxA
    rw [hl]
    refine ⟨hxC, ?_⟩
    intro y hy
    simpa [heq] using hl_le y hy
  have hg_lt (x : E d) (hxC : x ∈ C) (hxB : x ∉ B) :
      g x < g u := by
    have hle := hg_le x hxC
    apply lt_of_le_of_ne hle
    intro heq
    apply hxB
    rw [hg]
    refine ⟨hxC, ?_⟩
    intro y hy
    simpa [heq] using hg_le y hy
  let outside :=
    (faceVertices P C).filter (fun v => v ∉ B)
  have houtside : outside.Nonempty := by
    obtain ⟨v, hv, hvB⟩ :=
      exists_faceVertex_not_mem_of_ssubset P hB hC hBC
    refine ⟨v, ?_⟩
    simp [outside, hv, hvB]
  let ratio : E d → ℝ :=
    fun v => (l u - l v) / (g u - g v)
  obtain ⟨w, hwoutside, hwmin⟩ :=
    Finset.exists_min_image outside ratio houtside
  have hwdata :
      w ∈ faceVertices P C ∧ w ∉ B := by
    simpa [outside] using hwoutside
  have hwC : w ∈ C :=
    ((mem_faceVertices P C w).1 hwdata.1).2
  have hgwGap : 0 < g u - g w :=
    sub_pos.mpr (hg_lt w hwC hwdata.2)
  let t : ℝ := ratio w
  let q : StrongDual ℝ (E d) := l - t • g
  have hvertex_le (v : E d) (hv : v ∈ faceVertices P C) :
      q v ≤ q u := by
    have hvC : v ∈ C :=
      ((mem_faceVertices P C v).1 hv).2
    by_cases hvB : v ∈ B
    · have hgv := hg_eq v hvB
      simp only [q, sub_apply, smul_apply, smul_eq_mul]
      rw [hgv]
      exact sub_le_sub_right (hl_le v hvC) _
    · have hvoutside : v ∈ outside := by
        simp [outside, hv, hvB]
      have hgvGap : 0 < g u - g v :=
        sub_pos.mpr (hg_lt v hvC hvB)
      have hratio : t ≤ ratio v := by
        simpa [t] using hwmin v hvoutside
      have hbound :
          t * (g u - g v) ≤ l u - l v := by
        apply (le_div_iff₀ hgvGap).mp
        simpa [ratio] using hratio
      simp only [q, sub_apply, smul_apply, smul_eq_mul]
      linarith
  have hq_le (x : E d) (hxC : x ∈ C) :
      q x ≤ q u := by
    rw [exposedFace_eq_convexHull_faceVertices
      P hC.1 hC.2] at hxC
    exact map_le_on_convexHull q hvertex_le x hxC
  have htw :
      t * (g u - g w) = l u - l w := by
    dsimp [t, ratio]
    exact div_mul_cancel₀ _ hgwGap.ne'
  have hqw : q w = q u := by
    simp only [q, sub_apply, smul_apply, smul_eq_mul]
    linarith
  let D : Set (E d) := q.toExposed C
  have huD : u ∈ D := by
    change u ∈ C ∧ ∀ y ∈ C, q y ≤ q u
    exact ⟨huC, hq_le⟩
  have hwD : w ∈ D := by
    change w ∈ C ∧ ∀ y ∈ C, q y ≤ q w
    refine ⟨hwC, ?_⟩
    intro y hy
    rw [hqw]
    exact hq_le y hy
  have hDface : P.IsFace D :=
    isFace_trans P hC
      ⟨ContinuousLinearMap.toExposed.isExposed
          (l := q) (A := C),
        ⟨u, huD⟩⟩
  have hADsub : A ⊆ D := by
    intro x hxA
    have hxC : x ∈ C := hAB.1.trans hBC.1 hxA
    have hqx : q x = q u := by
      simp only [q, sub_apply, smul_apply, smul_eq_mul]
      rw [hl_eq x hxA, hg_eq x (hAB.1 hxA)]
    change x ∈ C ∧ ∀ y ∈ C, q y ≤ q x
    refine ⟨hxC, ?_⟩
    intro y hy
    rw [hqx]
    exact hq_le y hy
  have hwA : w ∉ A :=
    fun hwA => hwdata.2 (hAB.1 hwA)
  have hAD : A ⊂ D := by
    refine ⟨hADsub, ?_⟩
    intro hDA
    exact hwA (hDA hwD)
  obtain ⟨v, hvB, hvA⟩ := Set.exists_of_ssubset hAB
  have hvC : v ∈ C := hBC.1 hvB
  have hqv : q v < q u := by
    have hlv := hl_lt v hvC hvA
    have hgv := hg_eq v hvB
    simp only [q, sub_apply, smul_apply, smul_eq_mul]
    rw [hgv]
    linarith
  have hvD : v ∉ D := by
    intro hv
    exact (not_le_of_gt hqv) (hv.2 u huC)
  have hDC : D ⊂ C := by
    refine
      ⟨(ContinuousLinearMap.toExposed.isExposed
          (l := q) (A := C)).subset, ?_⟩
    intro hCD
    exact hvD (hCD hvC)
  have hdimAD :=
    faceDim_lt_of_ssubset P hA hDface hAD
  have hdimDC :=
    faceDim_lt_of_ssubset P hDface hC hDC
  have hdimD :
      ConvexPolytope.faceDim D =
        ConvexPolytope.faceDim B := by
    omega
  refine ⟨D, hDface, hAD, hDC, hdimD, ?_⟩
  intro hDB
  exact hwdata.2 (hDB ▸ hwD)

/-- The whole polytope is a nonempty face of itself. -/
theorem toSet_isFace {d : ℕ} (P : ConvexPolytope d) :
    P.IsFace P.toSet := by
  refine ⟨IsExposed.refl P.toSet, ?_⟩
  obtain ⟨v, hv⟩ := P.vertices_nonempty
  exact
    ⟨v, subset_convexHull ℝ (P.vertices : Set (E d)) hv⟩

/-- The next flag face, or the whole polytope above the final flag
face. -/
def panelUpperFace {d : ℕ} (P : ConvexPolytope d)
    (F : P.Flag) (i : Fin d) : Set (E d) :=
  if hi : i.val + 1 < d then
    F.face ⟨i.val + 1, hi⟩
  else
    P.toSet

theorem panelUpperFace_isFace {d : ℕ}
    (P : ConvexPolytope d) (F : P.Flag) (i : Fin d) :
    P.IsFace (panelUpperFace P F i) := by
  rw [panelUpperFace]
  split_ifs with hi
  · exact F.isFace ⟨i.val + 1, hi⟩
  · exact toSet_isFace P

theorem panelUpperFace_dim {d : ℕ}
    (P : ConvexPolytope d) (hfull : P.IsFullDim)
    (F : P.Flag) (i : Fin d) :
    ConvexPolytope.faceDim (panelUpperFace P F i) =
      i.val + 1 := by
  rw [panelUpperFace]
  split_ifs with hi
  · exact F.dim_eq ⟨i.val + 1, hi⟩
  · have hid : i.val + 1 = d := by omega
    change P.dim = i.val + 1
    rw [hfull, hid]

theorem flagFace_ssubset_panelUpperFace {d : ℕ}
    (P : ConvexPolytope d) (hfull : P.IsFullDim)
    (F : P.Flag) (i : Fin d) :
    F.face i ⊂ panelUpperFace P F i := by
  rw [panelUpperFace]
  split_ifs with hi
  · have hisucc : i < (⟨i.val + 1, hi⟩ : Fin d) := by
      change i.val < i.val + 1
      omega
    exact F.strict_mono i ⟨i.val + 1, hi⟩ hisucc
  · have hsubset : F.face i ⊆ P.toSet :=
      (F.isFace i).1.subset
    refine ⟨hsubset, ?_⟩
    intro hreverse
    have heq :
        F.face i = P.toSet :=
      Set.Subset.antisymm hsubset hreverse
    have hdim :=
      congrArg ConvexPolytope.faceDim heq
    have htop :
        ConvexPolytope.faceDim P.toSet = d := by
      change P.dim = d
      exact hfull
    rw [F.dim_eq i, htop] at hdim
    omega

/-- Replace one face of a flag once all lower faces lie properly below
the replacement and all upper faces lie properly above it. -/
def replaceFlag {d : ℕ} (P : ConvexPolytope d)
    (F : P.Flag) (i : Fin d) (D : Set (E d))
    (hD : P.IsFace D)
    (hdim : ConvexPolytope.faceDim D = i.val)
    (hbelow : ∀ k, k < i → F.face k ⊂ D)
    (habove : ∀ k, i < k → D ⊂ F.face k) :
    P.Flag where
  face k := if k = i then D else F.face k
  isFace k := by
    by_cases hki : k = i
    · subst k
      simpa using hD
    · simp [hki, F.isFace k]
  dim_eq k := by
    by_cases hki : k = i
    · subst k
      simpa using hdim
    · simp [hki, F.dim_eq k]
  strict_mono k l hkl := by
    by_cases hki : k = i
    · subst k
      have hli : l ≠ i := ne_of_gt hkl
      simpa [hli] using habove l hkl
    · by_cases hli : l = i
      · subst l
        simpa [hki] using hbelow k hkl
      · simpa [hki, hli] using F.strict_mono k l hkl

@[simp]
theorem replaceFlag_face_self {d : ℕ}
    (P : ConvexPolytope d) (F : P.Flag) (i : Fin d)
    (D : Set (E d)) (hD : P.IsFace D)
    (hdim : ConvexPolytope.faceDim D = i.val)
    (hbelow : ∀ k, k < i → F.face k ⊂ D)
    (habove : ∀ k, i < k → D ⊂ F.face k) :
    (replaceFlag P F i D hD hdim hbelow habove).face i = D := by
  simp [replaceFlag]

theorem replaceFlag_samePanelAt {d : ℕ}
    (P : ConvexPolytope d) (F : P.Flag) (i : Fin d)
    (D : Set (E d)) (hD : P.IsFace D)
    (hdim : ConvexPolytope.faceDim D = i.val)
    (hbelow : ∀ k, k < i → F.face k ⊂ D)
    (habove : ∀ k, i < k → D ⊂ F.face k) :
    SamePanelAt F
      (replaceFlag P F i D hD hdim hbelow habove) i := by
  intro k hki
  simp [replaceFlag, hki]

theorem replaceFlag_ne {d : ℕ}
    (P : ConvexPolytope d) (F : P.Flag) (i : Fin d)
    (D : Set (E d)) (hD : P.IsFace D)
    (hdim : ConvexPolytope.faceDim D = i.val)
    (hbelow : ∀ k, k < i → F.face k ⊂ D)
    (habove : ∀ k, i < k → D ⊂ F.face k)
    (hne : D ≠ F.face i) :
    replaceFlag P F i D hD hdim hbelow habove ≠ F := by
  intro h
  apply hne
  have hi := congrArg (fun G : P.Flag => G.face i) h
  simpa using hi

/-- Every panel of a full-dimensional finite convex polytope has a
distinct mate. -/
theorem hasPanelMates_of_fullDim {d : ℕ}
    (P : ConvexPolytope d) (hfull : P.IsFullDim) :
    HasPanelMates P := by
  intro F i
  let C := panelUpperFace P F i
  have hC : P.IsFace C :=
    panelUpperFace_isFace P F i
  have hBC : F.face i ⊂ C :=
    flagFace_ssubset_panelUpperFace P hfull F i
  have hCdim :
      ConvexPolytope.faceDim C = i.val + 1 :=
    panelUpperFace_dim P hfull F i
  by_cases hi0 : i.val = 0
  · obtain ⟨w, hwface, hwB⟩ :=
      exists_faceVertex_not_mem_of_ssubset
        P (F.isFace i) hC hBC
    have hwP : w ∈ P.vertices :=
      ((mem_faceVertices P C w).1 hwface).1
    have hwC : w ∈ C :=
      ((mem_faceVertices P C w).1 hwface).2
    let D : Set (E d) := {w}
    have hD : P.IsFace D := by
      simpa [D] using vertex_isFace P hwP
    have hDdim :
        ConvexPolytope.faceDim D = i.val := by
      rw [hi0]
      apply
        (Submission.FlagInvariants.faceDim_eq_zero_iff_subsingleton D).2
      simp [D]
    have hDC : D ⊂ C := by
      have hsub : D ⊆ C := by
        intro x hx
        simp [D] at hx
        subst x
        exact hwC
      refine ⟨hsub, ?_⟩
      intro hCD
      obtain ⟨u, huB⟩ := (F.isFace i).2
      have huC : u ∈ C := hBC.1 huB
      have huw : u ≠ w := by
        intro huw
        subst u
        exact hwB huB
      have huD : u ∉ D := by
        simp [D, huw]
      exact huD (hCD huC)
    have hne : D ≠ F.face i := by
      intro h
      apply hwB
      rw [← h]
      simp [D]
    have hbelow : ∀ k, k < i → F.face k ⊂ D := by
      intro k hki
      omega
    have habove : ∀ k, i < k → D ⊂ F.face k := by
      intro k hik
      have hCk : C ⊆ F.face k := by
        change panelUpperFace P F i ⊆ F.face k
        rw [panelUpperFace]
        split_ifs with hisucc
        · let j : Fin d := ⟨i.val + 1, hisucc⟩
          have hjk : j ≤ k := by
            change i.val + 1 ≤ k.val
            omega
          rcases hjk.eq_or_lt with hjk | hjk
          · subst k
            exact Set.Subset.rfl
          · exact (F.strict_mono j k hjk).1
        · omega
      refine ⟨hDC.1.trans hCk, ?_⟩
      intro hkD
      exact hDC.2 (hCk.trans hkD)
    let G :=
      replaceFlag P F i D hD hDdim hbelow habove
    refine ⟨G, ?_, ?_⟩
    · exact replaceFlag_ne P F i D hD hDdim
        hbelow habove hne
    · exact replaceFlag_samePanelAt P F i D hD hDdim
        hbelow habove
  · let j : Fin d := ⟨i.val - 1, by omega⟩
    let A : Set (E d) := F.face j
    have hA : P.IsFace A := F.isFace j
    have hAB : A ⊂ F.face i :=
      F.strict_mono j i (by
        change i.val - 1 < i.val
        omega)
    have hAdim :
        ConvexPolytope.faceDim A = i.val - 1 := by
      exact F.dim_eq j
    have hdimAB :
        ConvexPolytope.faceDim (F.face i) =
          ConvexPolytope.faceDim A + 1 := by
      rw [F.dim_eq i, hAdim]
      omega
    have hdimBC :
        ConvexPolytope.faceDim C =
          ConvexPolytope.faceDim (F.face i) + 1 := by
      rw [hCdim, F.dim_eq i]
    obtain ⟨D, hD, hAD, hDC, hDdim, hne⟩ :=
      alternate_middle_face P hA (F.isFace i) hC
        hAB hBC hdimAB hdimBC
    have hDdim' :
        ConvexPolytope.faceDim D = i.val := by
      rw [hDdim, F.dim_eq i]
    have hbelow : ∀ k, k < i → F.face k ⊂ D := by
      intro k hki
      have hkj : k ≤ j := by
        change k.val ≤ i.val - 1
        omega
      have hKA : F.face k ⊆ A := by
        rcases hkj.eq_or_lt with hkj | hkj
        · subst k
          exact Set.Subset.rfl
        · exact (F.strict_mono k j hkj).1
      refine ⟨hKA.trans hAD.1, ?_⟩
      intro hDk
      exact hAD.2 (hDk.trans hKA)
    have habove : ∀ k, i < k → D ⊂ F.face k := by
      intro k hik
      have hCk : C ⊆ F.face k := by
        change panelUpperFace P F i ⊆ F.face k
        rw [panelUpperFace]
        split_ifs with hisucc
        · let r : Fin d := ⟨i.val + 1, hisucc⟩
          have hrk : r ≤ k := by
            change i.val + 1 ≤ k.val
            omega
          rcases hrk.eq_or_lt with hrk | hrk
          · subst k
            exact Set.Subset.rfl
          · exact (F.strict_mono r k hrk).1
        · omega
      refine ⟨hDC.1.trans hCk, ?_⟩
      intro hkD
      exact hDC.2 (hCk.trans hkD)
    let G :=
      replaceFlag P F i D hD hDdim' hbelow habove
    refine ⟨G, ?_, ?_⟩
    · exact replaceFlag_ne P F i D hD hDdim'
        hbelow habove hne
    · exact replaceFlag_samePanelAt P F i D hD hDdim'
        hbelow habove

/-- Every regular polytope has the diamond property required by the
panel-reflection construction. -/
theorem hasDiamondPanels_of_regular {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular) :
    HasDiamondPanels P :=
  hasDiamondPanels_of_regular_of_hasPanelMates P hP
    (hasPanelMates_of_fullDim P hP.1)

end Submission.PanelExistence
