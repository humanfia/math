import Mathlib
import Submission.Obl.hs304_simply_connected_cw_comparison.CellFamily

/-!
# Lifted homotopies from cellular simplices to the section

For a cellular model `f : W → Y`, with the section `s` (`Section.lean`) and the cellular
approximations `c` (`CellFamily.lean`), every singular simplex `τ` of `W` carries a homotopy
`L τ` from `c τ` to `s (f ∘ c τ)` lying over the constant homotopy of `f ∘ c τ`,
compatibly with faces: the lifting problem on the prism `Δⁿ × I` has cellular boundary data.
-/

namespace Submission.Obl.hs304_simply_connected_cw_comparison

open CategoryTheory Convexity Opposite
open scoped Simplicial unitInterval

/-- The three closed pieces of the boundary of a prism: bottom, top, sides. -/
def prismPieces (m : ℕ) : Fin 3 → Set (PBdry m) :=
  ![{p | p.1.2 = 0}, {p | p.1.2 = 1}, {p | p.1.1 ∈ SBdry m}]

/-- Gluing a map on the boundary of a prism from its bottom, its top and its sides. -/
noncomputable def gluePrism {W : Type} [TopologicalSpace W] {m : ℕ} (b tp : C(Simplex m, W))
    (sd : C(SBdry m × I, W)) (h0 : ∀ x, sd (x, 0) = b x) (h1 : ∀ x, sd (x, 1) = tp x) :
    C(PBdry m, W) where
  toFun p := if hp : p.1.2 = 0 then b p.1.1 else if hp' : p.1.2 = 1 then tp p.1.1 else
    sd (⟨p.1.1, by rcases p.2 with (h | h) | h <;> simp_all⟩, p.1.2)
  continuous_toFun := by
    apply continuous_of_finite_closed_cover (prismPieces m)
    · intro i
      fin_cases i
      · exact isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
      · exact isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
      · exact (isClosed_sBdry m).preimage (continuous_fst.comp continuous_subtype_val)
    · intro p
      rcases p.2 with (h | h) | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
    · intro i
      fin_cases i
      · apply ContinuousOn.congr (f := fun p : PBdry m => b p.1.1)
          (b.continuous.comp (continuous_fst.comp continuous_subtype_val)).continuousOn
        intro p hp
        change p.1.2 = 0 at hp
        simp [hp]
      · apply ContinuousOn.congr (f := fun p : PBdry m => tp p.1.1)
          (tp.continuous.comp (continuous_fst.comp continuous_subtype_val)).continuousOn
        intro p hp
        change p.1.2 = 1 at hp
        simp [hp]
      · change ContinuousOn _ (setOf fun p : PBdry m => p.1.1 ∈ SBdry m)
        rw [continuousOn_iff_continuous_domRestrict]
        have : Set.domRestrict (setOf fun p : PBdry m => p.1.1 ∈ SBdry m) (fun p : PBdry m =>
            if hp : p.1.2 = 0 then b p.1.1 else if hp' : p.1.2 = 1 then tp p.1.1 else
              sd (⟨p.1.1, by rcases p.2 with (h | h) | h <;> simp_all⟩, p.1.2)) =
            fun q => sd (⟨q.1.1.1, q.2⟩, q.1.1.2) := by
          funext q
          simp only [Set.domRestrict]
          split_ifs with h0' h1'
          · rw [← h0 ⟨q.1.1.1, q.2⟩, ← h0']
          · rw [← h1 ⟨q.1.1.1, q.2⟩, ← h1']
          · rfl
        rw [this]
        exact sd.continuous.comp ((Continuous.subtype_mk
          (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) _).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))

theorem gluePrism_bot {W : Type} [TopologicalSpace W] {m : ℕ} (b tp : C(Simplex m, W))
    (sd : C(SBdry m × I, W)) (h0 : ∀ x, sd (x, 0) = b x) (h1 : ∀ x, sd (x, 1) = tp x)
    (t : Simplex m) : gluePrism b tp sd h0 h1 ⟨(t, 0), Or.inl (Or.inl rfl)⟩ = b t := by
  simp [gluePrism]

theorem gluePrism_top {W : Type} [TopologicalSpace W] {m : ℕ} (b tp : C(Simplex m, W))
    (sd : C(SBdry m × I, W)) (h0 : ∀ x, sd (x, 0) = b x) (h1 : ∀ x, sd (x, 1) = tp x)
    (t : Simplex m) : gluePrism b tp sd h0 h1 ⟨(t, 1), Or.inl (Or.inr rfl)⟩ = tp t := by
  simp [gluePrism]

theorem gluePrism_side {W : Type} [TopologicalSpace W] {m : ℕ} (b tp : C(Simplex m, W))
    (sd : C(SBdry m × I, W)) (h0 : ∀ x, sd (x, 0) = b x) (h1 : ∀ x, sd (x, 1) = tp x)
    (x : SBdry m) (r : I) : gluePrism b tp sd h0 h1 ⟨(x.1, r), Or.inr x.2⟩ = sd (x, r) := by
  simp only [gluePrism, ContinuousMap.coe_mk]
  split_ifs with h0' h1'
  · rw [h0', h0]
  · rw [h1', h1]
  · rfl

theorem gluePrism_mem {W : Type} [TopologicalSpace W] {m : ℕ} (b tp : C(Simplex m, W))
    (sd : C(SBdry m × I, W)) (h0 : ∀ x, sd (x, 0) = b x) (h1 : ∀ x, sd (x, 1) = tp x)
    (S : Set W) (hb : ∀ t, b t ∈ S) (htp : ∀ t, tp t ∈ S) (hsd : ∀ x, sd x ∈ S)
    (p : PBdry m) : gluePrism b tp sd h0 h1 p ∈ S := by
  simp only [gluePrism, ContinuousMap.coe_mk]
  split_ifs
  · exact hb _
  · exact htp _
  · exact hsd _

section Family

variable {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y] {f : C(W, Y)}
  {skel : ℕ → Set W}

/-- A section of the singular simplices together with cellular approximations. -/
structure SCData (f : C(W, Y)) (skel : ℕ → Set W) where
  s : ∀ n, Sing (TopCat.of Y) n → Sing (TopCat.of W) n
  hs : ∀ n, CellularModel.SectionGood (f := f) (skel := skel) n (s n) ∧
    ∀ (sg : Sing (TopCat.of Y) (n + 1)) (i : Fin (n + 2)),
      s n ((TopCat.toSSet.obj _).δ i sg) = (TopCat.toSSet.obj _).δ i (s (n + 1) sg)
  C : ∀ n, Sing (TopCat.of W) n → C(Simplex n × I, W)
  hC : ∀ n, CellularModel.CellGood (skel := skel) n (C n) ∧
    ∀ (τ' : Sing (TopCat.of W) (n + 1)) (i : Fin (n + 2)) (t : Simplex n) (s : I),
      C n ((TopCat.toSSet.obj _).δ i τ') (t, s) = C (n + 1) τ' (face i t, s)

/-- The singular simplex `f ∘ x`. -/
noncomputable def fsimp (f : C(W, Y)) {n : ℕ} (x : Sing (TopCat.of W) n) : Sing (TopCat.of Y) n :=
  (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) x

theorem smap_fsimp (f : C(W, Y)) {n : ℕ} (x : Sing (TopCat.of W) n) (t : Simplex n) :
    smap (fsimp f x) t = f (smap x t) := rfl

theorem fsimp_δ (f : C(W, Y)) {n : ℕ} (x : Sing (TopCat.of W) (n + 1)) (i : Fin (n + 2)) :
    fsimp f ((TopCat.toSSet.obj _).δ i x) = (TopCat.toSSet.obj _).δ i (fsimp f x) := by
  apply smap_injective; ext t
  rfl

theorem mem_pBdry_bot {m : ℕ} (t : Simplex m) : ((t, 0) : Simplex m × I) ∈ PBdry m :=
  Or.inl (Or.inl rfl)

theorem mem_pBdry_top {m : ℕ} (t : Simplex m) : ((t, 1) : Simplex m × I) ∈ PBdry m :=
  Or.inl (Or.inr rfl)

theorem mem_pBdry_side {m : ℕ} (x : SBdry m) (r : I) : ((x.1, r) : Simplex m × I) ∈ PBdry m :=
  Or.inr x.2

namespace SCData

variable (D : SCData f skel)

/-- The end of a cellular approximation homotopy. -/
noncomputable def cend (n : ℕ) : C(Simplex n, Simplex n × I) :=
  (ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)

/-- The cellular approximation of a singular simplex. -/
noncomputable def cc (n : ℕ) (τ : Sing (TopCat.of W) n) : Sing (TopCat.of W) n :=
  ssimp ((D.C n τ).comp (cend n))

theorem smap_cc (n : ℕ) (τ : Sing (TopCat.of W) n) (t : Simplex n) :
    smap (D.cc n τ) t = D.C n τ (t, 1) := by
  simp [cc, cend]


/-- The target of the lifted homotopy: the section applied to `f ∘ c τ`. -/
noncomputable def tgt (n : ℕ) (τ : Sing (TopCat.of W) n) : Sing (TopCat.of W) n :=
  D.s n (fsimp f (D.cc n τ))

theorem f_smap_tgt (n : ℕ) (τ : Sing (TopCat.of W) n) (t : Simplex n) :
    f (smap (D.tgt n τ) t) = f (D.C n τ (t, 1)) := by
  rw [tgt, (D.hs n).1.1, smap_fsimp, smap_cc]

theorem cc_δ (n : ℕ) (τ' : Sing (TopCat.of W) (n + 1)) (i : Fin (n + 2)) :
    D.cc n ((TopCat.toSSet.obj _).δ i τ') = (TopCat.toSSet.obj _).δ i (D.cc (n + 1) τ') := by
  apply smap_injective; ext t
  rw [smap_δ_apply, smap_cc, smap_cc, (D.hC n).2]

theorem tgt_δ (n : ℕ) (τ' : Sing (TopCat.of W) (n + 1)) (i : Fin (n + 2)) :
    D.tgt n ((TopCat.toSSet.obj _).δ i τ') = (TopCat.toSSet.obj _).δ i (D.tgt (n + 1) τ') := by
  rw [tgt, tgt, cc_δ, fsimp_δ, (D.hs n).2]

/-- The properties of the lifted homotopies in dimension `n`. -/
def LiftGood (n : ℕ) (L : Sing (TopCat.of W) n → C(Simplex n × I, W)) : Prop :=
  (∀ τ t, L τ (t, 0) = D.C n τ (t, 1)) ∧ (∀ τ t, L τ (t, 1) = smap (D.tgt n τ) t) ∧
    (∀ τ t r, f (L τ (t, r)) = f (D.C n τ (t, 1))) ∧ (∀ τ p, L τ p ∈ skel (n + 2)) ∧
    ∀ τ' : Sing (TopCat.of W) (n + 1), FacesCompat (fun i => L ((TopCat.toSSet.obj _).δ i τ'))

theorem prism_step (hM : CellularModel f skel) {m : ℕ} (τ : Sing (TopCat.of W) m)
    (sd : C(SBdry m × I, W)) (h0 : ∀ x, sd (x, 0) = D.C m τ (x.1, 1))
    (h1 : ∀ x, sd (x, 1) = smap (D.tgt m τ) x.1)
    (hf : ∀ x r, f (sd (x, r)) = f (D.C m τ (x.1, 1))) (hsk : ∀ q, sd q ∈ skel (m + 1)) :
    ∃ w : C(Simplex m × I, W), (∀ t, w (t, 0) = D.C m τ (t, 1)) ∧
      (∀ t, w (t, 1) = smap (D.tgt m τ) t) ∧ (∀ (x : SBdry m) r, w (x.1, r) = sd (x, r)) ∧
      (∀ t r, f (w (t, r)) = f (D.C m τ (t, 1))) ∧ ∀ p, w p ∈ skel (m + 2) := by
  let b : C(Simplex m, W) := (D.C m τ).comp (cend m)
  let tp : C(Simplex m, W) := smap (D.tgt m τ)
  let u := gluePrism b tp sd h0 h1
  let v : C(Simplex m × I, Y) := (f.comp b).comp ContinuousMap.fst
  obtain ⟨w, hw1, hw2, hw3⟩ := hM.lift_of_homeo (prismDisk m) (prismDisk_bdry_iff m) u
    (gluePrism_mem b tp sd h0 h1 _ (fun t => ((D.hC m).1.2.1 τ t))
      (fun t => (D.hs m).1.2.1 _ t) hsk)
    v (fun p => by
      simp only [u, v, gluePrism, ContinuousMap.coe_mk, ContinuousMap.comp_apply,
        ContinuousMap.fst_apply]
      split_ifs
      · rfl
      · exact D.f_smap_tgt m τ p.1.1
      · exact hf _ _)
  refine ⟨w, fun t => ?_, fun t => ?_, fun x r => ?_, fun t r => ?_, hw1⟩
  · rw [hw2 ⟨(t, 0), mem_pBdry_bot t⟩]
    exact (gluePrism_bot b tp sd h0 h1 t).trans rfl
  · rw [hw2 ⟨(t, 1), mem_pBdry_top t⟩]
    exact gluePrism_top b tp sd h0 h1 t
  · rw [hw2 ⟨(x.1, r), mem_pBdry_side x r⟩]
    exact gluePrism_side b tp sd h0 h1 x r
  · rw [hw3]; rfl

theorem exists_liftFamily (hM : CellularModel f skel) :
    ∃ L : ∀ n, Sing (TopCat.of W) n → C(Simplex n × I, W), ∀ n,
      D.LiftGood n (L n) ∧
      ∀ (τ' : Sing (TopCat.of W) (n + 1)) (i : Fin (n + 2)) (t : Simplex n) (r : I),
        L n ((TopCat.toSSet.obj _).δ i τ') (t, r) = L (n + 1) τ' (face i t, r) := by
  apply exists_seq (A := fun n => Sing (TopCat.of W) n → C(Simplex n × I, W))
    (fun n L => D.LiftGood n L)
    (fun n L L' => ∀ (τ' : Sing (TopCat.of W) (n + 1)) (i : Fin (n + 2)) (t : Simplex n)
      (r : I), L ((TopCat.toSSet.obj _).δ i τ') (t, r) = L' τ' (face i t, r))
  · have hb : ∀ x : SBdry 0, False := fun x => sBdry_zero_empty x.1 x.2
    have key : ∀ τ : Sing (TopCat.of W) 0, ∃ w : C(Simplex 0 × I, W),
        (∀ t, w (t, 0) = D.C 0 τ (t, 1)) ∧ (∀ t, w (t, 1) = smap (D.tgt 0 τ) t) ∧
        (∀ t r, f (w (t, r)) = f (D.C 0 τ (t, 1))) ∧ ∀ p, w p ∈ skel 2 := by
      intro τ
      obtain ⟨w, h1, h2, -, h4, h5⟩ := D.prism_step hM τ
        ⟨fun q => (hb q.1).elim, by
          have : IsEmpty (SBdry 0 × I) := ⟨fun q => hb q.1⟩
          exact continuous_of_discreteTopology⟩
        (fun x => (hb x).elim) (fun x => (hb x).elim) (fun x => (hb x).elim)
        (fun q => (hb q.1).elim)
      exact ⟨w, h1, h2, h4, h5⟩
    choose w hw1 hw2 hw3 hw4 using key
    exact ⟨w, ⟨hw1, hw2, hw3, hw4, fun τ' => facesCompat_zero _⟩⟩
  · intro n L hL
    obtain ⟨hL1, hL2, hL3, hL4, hL5⟩ := hL
    let sd : Sing (TopCat.of W) (n + 1) → C(SBdry (n + 1) × I, W) := fun τ' =>
      glueFaces (fun i => L ((TopCat.toSSet.obj _).δ i τ')) (hL5 τ')
    have happly : ∀ τ' (x : SBdry (n + 1)) (r : I) (i : Fin (n + 2)), x.1.weights i = 0 →
        sd τ' (x, r) = L ((TopCat.toSSet.obj _).δ i τ') (faceRetract i x.1, r) :=
      fun τ' x r i hi => glueFaces_apply _ _ (x, r) i hi
    have hCδ : ∀ τ' (x : SBdry (n + 1)) (i : Fin (n + 2)), x.1.weights i = 0 →
        D.C n ((TopCat.toSSet.obj _).δ i τ') (faceRetract i x.1, 1) = D.C (n + 1) τ' (x.1, 1) := by
      intro τ' x i hi
      rw [(D.hC n).2, face_faceRetract i x.1 hi]
    have key : ∀ τ' : Sing (TopCat.of W) (n + 1), ∃ w : C(Simplex (n + 1) × I, W),
        (∀ t, w (t, 0) = D.C (n + 1) τ' (t, 1)) ∧
        (∀ t, w (t, 1) = smap (D.tgt (n + 1) τ') t) ∧
        (∀ (x : SBdry (n + 1)) r, w (x.1, r) = sd τ' (x, r)) ∧
        (∀ t r, f (w (t, r)) = f (D.C (n + 1) τ' (t, 1))) ∧ ∀ p, w p ∈ skel (n + 1 + 2) := by
      intro τ'
      apply D.prism_step hM τ' (sd τ')
      · intro x
        obtain ⟨i, hi⟩ := x.2
        rw [happly τ' x 0 i hi, hL1, hCδ τ' x i hi]
      · intro x
        obtain ⟨i, hi⟩ := x.2
        rw [happly τ' x 1 i hi, hL2, D.tgt_δ, smap_δ_apply, face_faceRetract i x.1 hi]
      · intro x r
        obtain ⟨i, hi⟩ := x.2
        rw [happly τ' x r i hi, hL3, hCδ τ' x i hi]
      · intro q
        obtain ⟨i, hi⟩ := q.1.2
        rw [show q = (q.1, q.2) from rfl, happly τ' q.1 q.2 i hi]
        exact hL4 _ _
    choose w hw1 hw2 hw3 hw4 hw5 using key
    have hR : ∀ (τ' : Sing (TopCat.of W) (n + 1)) (i : Fin (n + 2)) (t : Simplex n) (r : I),
        L ((TopCat.toSSet.obj _).δ i τ') (t, r) = w τ' (face i t, r) := by
      intro τ' i t r
      rw [hw3 τ' ⟨face i t, face_mem_sBdry i t⟩ r]
      exact (glueFaces_face (P := I) _ (hL5 τ') i t r).symm
    refine ⟨w, ⟨hw1, hw2, hw4, hw5, fun τ'' => ?_⟩, hR⟩
    apply facesCompat_of
    intro i j hij u p
    rw [← hR, ← hR, sset_δ_δ i j hij]

end SCData

end Family

end Submission.Obl.hs304_simply_connected_cw_comparison
