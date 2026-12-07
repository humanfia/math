import Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands.Layout

namespace Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands

open Function Filter Set Topology Metric
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open scoped ContDiff

noncomputable section

private theorem window {E U : Set ℝ} (fin : E.Finite) {c : ℝ} (hu : U ∈ 𝓝 c) :
    ∃ r > 0, Icc (c-r) (c+r) ⊆ U ∧ ∀ t ∈ Icc (c-r) (c+r), t ≠ c → t ∉ E := by
  have clear : (E \ {c})ᶜ ∈ 𝓝 c := (fin.sdiff (t := {c})).isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hu clear)
  rw [Real.closedBall_eq_Icc] at sub
  exact ⟨r,hr,sub.trans inter_subset_left,fun t ht ne et => (sub ht).2 ⟨et,ne⟩⟩

/-- Beginning below the compact region, extend finite alternating layouts
past every real height. At a marked proper height the middle tile is a
band. At every other height it can be a disk slab. -/
theorem sweep_cuts {K R : Set Plane} (S : SweepRegion K R) (P F : Set ℝ)
    (pf : P.Finite) (ff : F.Finite) (sep : Disjoint P F)
    (turns_clear : Disjoint (Prod.fst '' S.turns) P) :
    ∃ C : Cuts K R, (∀ p ∈ K, p.1 ∈ P → p ∈ bandsImage C.band width) ∧
      ∀ p ∈ bandsImage C.band strip, p.1 ∉ F := by
  let T := Prod.fst '' S.turns
  let E := T ∪ P ∪ F
  have fe : E.Finite := ((S.finite.image _).union pf).union ff
  have te : T ⊆ E := fun _ h => Or.inl (Or.inl h)
  have pe : P ⊆ E := fun _ h => Or.inl (Or.inr h)
  have ef : F ⊆ E := fun _ h => Or.inr h
  let all := E ∪ Prod.fst '' K
  have ca : IsCompact all := fe.isCompact.union (S.compact.image continuous_fst)
  obtain ⟨m,low⟩ := ca.bddBelow
  obtain ⟨M,high⟩ := ca.bddAbove
  let a := m-2
  let x₀ := m-1
  have lowK {p : Plane} (h : p ∈ K) : m ≤ p.1 := low (Or.inr (mem_image_of_mem Prod.fst h))
  have lowE {v : ℝ} (h : v ∈ E) : m ≤ v := low (Or.inl h)
  have ax : a < x₀ := by dsimp [a,x₀]; linarith
  have xm : x₀ < m := by dsimp [x₀]; linarith
  let A := {x : ℝ | x ∉ E ∧ Nonempty (Layout K R P F a x)}
  have ne : A.Nonempty := by
    have empty : slabSet K a x₀ = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp =>
      xm.not_ge ((lowK hp.1).trans hp.2.2)
    have disks : DiskFamily (slabSet K a x₀) := by
      rw [empty]
      exact ⟨0,Fin.elim0,fun p _ _ => p.1.elim0,Set.range_eq_empty _⟩
    exact ⟨x₀,fun h => xm.not_ge (lowE h),Layout.of_disks ax disks
      (disjoint_left.mpr fun _ h hp => xm.not_ge ((lowE (pe hp)).trans h.2))⟩
  have extend {x y z : ℝ} (hx : x ∈ A) (xy : x < y) (yz : y < z) (endok : z ∉ E)
      (B : Nonempty (BandSlab K R x y)) (D : DiskFamily (slabSet K y z))
      (free : ∀ v ∈ Icc x y, v ∉ F) (noP : ∀ v ∈ Icc y z, v ∉ P) : z ∈ A := by
    obtain ⟨b⟩ := B
    obtain ⟨l⟩ := hx.2
    exact ⟨endok,l.extend xy yz b D (disjoint_left.mpr free) (disjoint_left.mpr noP)⟩
  have extend_regular {x : ℝ} (hx : x ∈ A) : ∃ z ∈ A, x < z := by
    obtain ⟨U,hu,band⟩ := regular_slabs S (fun h => hx.1 (te h))
    obtain ⟨r,hr,sub,out⟩ := window fe hu
    let y := x + r/2
    let z := x + r
    have xy : x < y := by dsimp [y]; linarith
    have yz : y < z := by dsimp [y,z]; linarith
    have W (t : ℝ) (ht : t ∈ Icc x z) : t ∈ Icc (x-r) (x+r) := ⟨by linarith [ht.1],ht.2⟩
    have miss (t : ℝ) (ht : t ∈ Icc x z) : t ∉ E := by
      rcases eq_or_ne t x with rfl | h
      · exact hx.1
      · exact out t (W t ht) h
    have s1 := Icc_subset_Icc (le_refl x) yz.le
    have s2 := Icc_subset_Icc xy.le (le_refl z)
    have B := band x y xy (fun t ht => sub (W t (s1 ht)))
    obtain ⟨C⟩ := band y z yz (fun t ht => sub (W t (s2 ht)))
    exact ⟨z,extend hx xy yz (miss _ (right_mem_Icc.mpr (xy.trans yz).le)) B C.disks
      (fun t ht h => miss _ (s1 ht) (ef h)) (fun t ht h => miss _ (s2 ht) (pe h)),xy.trans yz⟩
  have unbounded : ¬ BddAbove A := by
    intro bdd
    let c := sSup A
    have upper {x : ℝ} (hx : x ∈ A) : x ≤ c := le_csSup bdd hx
    have nc : c ∉ A := by
      intro hc
      obtain ⟨z,hz,cz⟩ := extend_regular hc
      exact cz.not_ge (upper hz)
    have prev {t : ℝ} (tc : t < c) : ∃ x ∈ A, t < x ∧ x < c := by
      obtain ⟨x,hx,lt⟩ := exists_lt_of_lt_csSup ne tc
      exact ⟨x,hx,lt,lt_of_le_of_ne (upper hx) (fun e => nc (e ▸ hx))⟩
    by_cases mark : c ∈ P
    · have clear : c ∉ T := fun h => disjoint_left.mp turns_clear h mark
      obtain ⟨U,hu,band⟩ := regular_slabs S clear
      obtain ⟨r,hr,sub,other⟩ := window fe hu
      obtain ⟨x,hx,rx,xc⟩ := prev (show c-r < c by linarith)
      let y := c + r/2
      let z := c + r
      have cy : c < y := by dsimp [y]; linarith
      have yz : y < z := by dsimp [y,z]; linarith
      have s1 : Icc x y ⊆ Icc (c-r) (c+r) := Icc_subset_Icc rx.le yz.le
      have s2 : Icc y z ⊆ Icc (c-r) (c+r) := Icc_subset_Icc ((rx.trans (xc.trans cy)).le) le_rfl
      have B := band _ _ (xc.trans cy) (s1.trans sub)
      obtain ⟨C⟩ := band _ _ yz (s2.trans sub)
      have hz : z ∈ A := by
        apply extend hx (xc.trans cy) yz (other _ (s2 (right_mem_Icc.mpr yz.le)) (cy.trans yz).ne') B C.disks
        · intro t ht hf
          rcases eq_or_ne t c with rfl | neq
          · exact disjoint_left.mp sep mark hf
          · exact other _ (s1 ht) neq (ef hf)
        · exact fun t ht hp => other _ (s2 ht) (cy.trans_le ht.1).ne' (pe hp)
      exact (cy.trans yz).not_ge (upper hz)
    · have diskWindow : ∃ U ∈ 𝓝 c, ∀ x z, x < c → c < z → Icc x z ⊆ U → DiskFamily (slabSet K x z) := by
        by_cases h : c ∈ T
        · exact singular_slabs S h
        · obtain ⟨U,hu,b⟩ := regular_slabs S h
          exact ⟨U,hu,fun x z xc cz sub => (b x z (xc.trans cz) sub).some.disks⟩
      obtain ⟨U,hu,disk⟩ := diskWindow
      obtain ⟨r,hr,sub,other⟩ := window fe (inter_mem hu (pf.isClosed.isOpen_compl.mem_nhds mark))
      obtain ⟨x,hx,rx,xc⟩ := prev (show c-r < c by linarith)
      obtain ⟨V,hV,band⟩ := regular_slabs S (c := x) (fun h => hx.1 (te h))
      obtain ⟨δ,hδ,inner,_⟩ := window fe (inter_mem hV (inter_mem
        (fe.isClosed.isOpen_compl.mem_nhds hx.1) (Iio_mem_nhds xc)))
      let y := x+δ
      let z := c+r
      have xy : x < y := by dsimp [y]; linarith
      have s1 : Icc x y ⊆ Icc (x-δ) (x+δ) := Icc_subset_Icc (by linarith) le_rfl
      have yc : y < c := (inner (s1 (right_mem_Icc.mpr xy.le))).2.2
      have cz : c < z := by dsimp [z]; linarith
      have s2 : Icc y z ⊆ Icc (c-r) (c+r) := Icc_subset_Icc (rx.trans xy).le le_rfl
      have hz : z ∈ A := extend hx xy (yc.trans cz)
        (other _ (s2 (right_mem_Icc.mpr (yc.trans cz).le)) cz.ne')
        (band _ _ xy (fun _ ht => (inner (s1 ht)).1)) (disk _ _ yc cz (fun _ ht => (sub (s2 ht)).1))
        (fun _ ht hf => (inner (s1 ht)).2.1 (ef hf)) (fun _ ht => (sub (s2 ht)).2)
      exact cz.not_ge (upper hz)
  obtain ⟨b,hb,large⟩ := not_bddAbove_iff.mp unbounded M
  obtain ⟨L⟩ := hb.2
  have cov : slabSet K a b = K := by
    refine Subset.antisymm (fun _ h => h.1) (fun p h => ⟨h,?_,?_⟩)
    · exact (ax.trans xm).le.trans (lowK h)
    · exact (high (Or.inr (mem_image_of_mem Prod.fst h))).trans large.le
  have copy {K' : Set Plane} (C : Cuts K' R) (hit : ∀ p ∈ K', p.1 ∈ P → p ∈ bandsImage C.band width)
      (clear : ∀ p ∈ bandsImage C.band strip, p.1 ∉ F) (eq : K' = K) :
      ∃ C : Cuts K R, (∀ p ∈ K, p.1 ∈ P → p ∈ bandsImage C.band width) ∧
        ∀ p ∈ bandsImage C.band strip, p.1 ∉ F := by
    subst K'; exact ⟨C,hit,clear⟩
  exact copy L.cuts L.proper L.avoid cov

end
end Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands
