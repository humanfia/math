import Submission.Obl.Piccirillo__shearedDoubleZeroExact.Bounds

/-! Closed walks in the resolution permutation. Checking both permitted bits
at each port makes one walk valid for the entire face. -/
namespace Submission.Obl.Piccirillo__shearedDoubleZeroExact

open Submission.Lib.BraidLee Submission.Lib.LeeSaddles
variable {b : KnotBraid} {n : ℕ}

structure Chart (b : KnotBraid) (n : ℕ) where
  index : Node b ≃ Fin n
  cross : Fin n → Crossing b
  jump : Bool → Fin n → ℕ
  addr : Crossing b → Bool → Fin n
  step_eq : ∀ s u, (index (resolutionPerm s (index.symm u))).val = jump (s (cross u)) u
  addr_eq : ∀ j side, index.symm (addr j side) = corner j side
  cross_addr : ∀ j side, cross (addr j side) = j
  distinct : ∀ j side, jump false (addr j side) ≠ jump true (addr j side)

variable {α : Type}
def pathTest (link : α → α → Bool) (r : α) : List α → Bool
  | [] => true
  | p :: ps => link p (ps.headD r) && pathTest link r ps

private theorem next_mem {link : α → α → Bool} {r : α} {ps : List α}
    (check : pathTest link r ps = true) {p : α} (hp : p ∈ ps) :
    ∃ q, link p q = true ∧ (q ∈ ps ∨ q = r) := by
  induction ps with
  | nil => simp_all
  | cons u us ih =>
    obtain ⟨hd,ht⟩ := Bool.and_eq_true_iff.mp check
    rcases List.mem_cons.mp hp with rfl|hu
    · exact ⟨_,hd,by cases us <;> simp⟩
    obtain ⟨q,hq,hm⟩ := ih ht hu
    exact ⟨q,hq,hm.imp_left (List.mem_cons_of_mem _)⟩

private theorem constant_on_path {β : Type} {link : α → α → Bool} {r : α} {ps : List α}
    (check : pathTest link r ps = true) (obs : α → β)
    (agree : ∀ u v, link u v = true → obs u = obs v) {u : α} (hu : u ∈ ps) : obs u = obs r := by
  induction ps generalizing u with
  | nil => simp_all
  | cons v vs ih =>
    obtain ⟨hd,ht⟩ := Bool.and_eq_true_iff.mp check
    rcases List.mem_cons.mp hu with rfl|hm
    · apply (agree _ _ hd).trans
      cases vs with
      | nil => rfl
      | cons w ws => exact ih ht List.mem_cons_self
    exact ih ht hm

namespace Chart
variable (C : Chart b n)

def link (m0 m1 : ℕ) (u v : Fin n) : Bool :=
  (m1.testBit (C.cross u).val || C.jump false u == v.val) &&
  (m0.testBit (C.cross u).val || C.jump true u == v.val)

def topLink (m0 : ℕ) (u v : Fin n) : Bool :=
  C.jump (!m0.testBit (C.cross u).val) u == v.val

def Follow (s : Resolution b) (link : Fin n → Fin n → Bool) :=
  ∀ u v, link u v = true → resolutionPerm s (C.index.symm u) = C.index.symm v

theorem follows {F : Face b} {s : Resolution b} (hs : F.Fits s) :
    C.Follow s (C.link (F.mask false) (F.mask true)) := by
  intro u v huv
  apply C.index.injective
  apply Fin.ext
  rw [C.step_eq,Equiv.apply_symm_apply]
  obtain ⟨hl,hh⟩ := Bool.and_eq_true_iff.mp huv
  cases hv : s (C.cross u) with
  | false =>
    rcases Bool.or_eq_true_iff.mp hl with h|h
    · have := hs _ ((F.mask_bit ..).mp h); simp_all
    exact beq_iff_eq.mp h
  | true =>
    rcases Bool.or_eq_true_iff.mp hh with h|h
    · have := hs _ ((F.mask_bit ..).mp h); simp_all
    exact beq_iff_eq.mp h

theorem follows_top (F : Face b) : C.Follow F.upper (C.topLink (F.mask false)) := by
  intro u v h
  apply C.index.injective
  apply Fin.ext
  rw [C.step_eq, Equiv.apply_symm_apply]
  exact beq_iff_eq.mp h

def obs (s : Resolution b) (u : Fin n) := circleOf s (C.index.symm u)

theorem observe {s : Resolution b} {link : Fin n → Fin n → Bool} (hf : C.Follow s link)
    {r : Fin n} {ps : List (Fin n)} (check : pathTest link r ps = true) {u : Fin n} (hu : u ∈ ps) :
    C.obs s u = C.obs s r := by
  apply constant_on_path check _ _ hu
  intro u v h
  apply (circleOf_eq_iff_sameCycle ..).mpr
  exact ⟨1, by rw [zpow_one,hf _ _ h]⟩

theorem membership {s : Resolution b} {link : Fin n → Fin n → Bool} (hf : C.Follow s link)
    {r : Fin n} {ps : List (Fin n)} (check : pathTest link r ps = true) (hr : r ∈ ps) (u : Fin n) :
    u ∈ ps ↔ C.obs s u = C.obs s r := by
  refine ⟨C.observe hf check, fun eq => ?_⟩
  have cyc := (circleOf_eq_iff_sameCycle s _ _).mp eq.symm
  obtain ⟨k,_,hk⟩ := cyc.exists_pow_eq'
  have seen (k : ℕ) : C.index ((resolutionPerm s ^ k) (C.index.symm r)) ∈ ps := by
    induction k with
    | zero => simpa using hr
    | succ k ih =>
      obtain ⟨v,hit,hv⟩ := next_mem check ih
      have e := hf _ _ hit
      rw [Equiv.symm_apply_apply] at e
      rw [pow_succ',Equiv.Perm.mul_apply,e,Equiv.apply_symm_apply]
      exact hv.elim id (fun h => h ▸ hr)
  simpa [hk] using seen k

theorem away {F : Face b} {r : Fin n} {ps : List (Fin n)}
    (check : pathTest (C.link (F.mask false) (F.mask true)) r ps = true) (hr : r ∈ ps) :
    F.Away (C.index.symm r) := by
  intro s hs k free meets
  have corner_mem (side : Bool) (eq : C.obs s r = circleOf s (corner k side)) : False := by
    have m := (C.membership (C.follows hs) check hr (C.addr k side)).mpr (by
      simpa [obs,C.addr_eq] using eq.symm)
    obtain ⟨v,hv,_⟩ := next_mem check m
    obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp hv
    have off (v : Bool) : (F.mask v).testBit k.val = false := by
      apply Bool.eq_false_iff.mpr
      exact fun h => free (List.mem_map_of_mem ((F.mask_bit ..).mp h))
    simp only [C.cross_addr,off,Bool.false_or,beq_iff_eq] at h0 h1
    exact C.distinct k side (h0.trans h1.symm)
  rcases (meets_iff_source ..).mp meets with h|h
  · exact corner_mem false h
  · exact corner_mem true h

theorem apart {s : Resolution b} {F : Face b} {j : Crossing b} {side : Bool}
    {r : Fin n} {ps : List (Fin n)}
    (check : pathTest (C.link (F.mask false) (F.mask true)) r ps = true) (hr : r ∈ ps)
    (inner : C.addr j side ∈ ps) (outer : C.addr j (!side) ∉ ps) (hs : F.Fits s) :
    leftCircle j s ≠ rightCircle j s := by
  have iff := C.membership (C.follows hs) check hr
  have h₁ := (iff _).mp inner
  have h₂ := mt (iff _).mpr outer
  intro eq
  apply h₂
  apply Eq.trans _ h₁
  cases side <;> simp only [obs,C.addr_eq,corner,Bool.not_false,Bool.not_true,Bool.false_eq_true,
    ↓reduceIte] <;> first | exact eq | exact eq.symm

/-- Check a curl with the two masks specialized to machine-sized numerals. -/
theorem curlCert (F : Face b) (j : Crossing b) (v side : Bool) (ps : List (Fin n)) (m0 m1 : ℕ)
    (hf : F.Free j) (m₀ : (F.fix j v).mask false = m0) (m₁ : (F.fix j v).mask true = m1)
    (check : pathTest (C.link m0 m1) (C.addr j side) ps = true)
    (inner : C.addr j side ∈ ps) (outer : C.addr j (!side) ∉ ps)
    (rest : ((F.fix j v).pin (corner j side) (!v)).Good) : F.Good := by
  subst m0 m1
  apply F.curl j v side hf _ _ rest
  · exact fun _ hs => C.apart check inner inner outer hs
  · simpa only [C.addr_eq] using C.away check inner

theorem bigonCert (F : Face b) (j k : Crossing b) (sj sk : Bool) (ps : List (Fin n)) (m0 m1 : ℕ)
    (ne : j ≠ k) (fj : F.Free j) (fk : F.Free k)
    (m₀ : ((F.fix j false).fix k true).mask false = m0)
    (m₁ : ((F.fix j false).fix k true).mask true = m1)
    (check : pathTest (C.link m0 m1) (C.addr j sj) ps = true)
    (ij : C.addr j sj ∈ ps) (oj : C.addr j (!sj) ∉ ps)
    (ik : C.addr k sk ∈ ps) (ok : C.addr k (!sk) ∉ ps)
    (rest : ((F.fix j true).fix k false).Good) : F.Good := by
  subst m0 m1
  apply F.bigon j k sj sk ne fj fk _ _ rest
  · intro s hs hj hk
    have fits : ((F.fix j false).fix k true).Fits s := by simp [Face.fits_fix,hs,hj,hk]
    refine ⟨C.apart check ij ij oj fits,C.apart check ij ik ok fits,?_⟩
    simpa only [obs,C.addr_eq] using (C.observe (C.follows fits) check ik).symm
  · simpa only [C.addr_eq] using C.away check ij

theorem upperCount [NeZero n] (F : Face b) (cycles : List (List (Fin n))) (m0 : ℕ)
    (mask : F.mask false = m0)
    (paths : cycles.all (fun l => pathTest (C.topLink m0) (l.headD 0) l) = true)
    (cover : numberBits Fin.val cycles.flatten = 2 ^ n - 1) :
    Nat.card (Circle F.upper) ≤ cycles.length := by
  subst m0
  let f (i : Fin cycles.length) := C.obs F.upper (cycles[i].headD 0)
  have surj : Function.Surjective f := by
    intro c
    induction c using Quot.ind with
    | _ p =>
      let u := C.index p
      have mem : u ∈ cycles.flatten := by
        have bit : (numberBits Fin.val cycles.flatten).testBit u.val = true := by
          simp [cover,Nat.testBit_two_pow_sub_one,u.isLt]
        obtain ⟨v,hv,eq⟩ := (mem_numberBits ..).mp bit
        exact (Fin.ext eq : v = u) ▸ hv
      obtain ⟨l,hl,hu⟩ := List.mem_flatten.mp mem
      obtain ⟨i,hi,he⟩ := List.getElem_of_mem hl
      have walk := List.all_eq_true.mp paths _ hl
      have eq := C.observe (C.follows_top F) walk hu
      refine ⟨⟨i,hi⟩,?_⟩
      change C.obs F.upper (cycles[i].headD 0) = circleOf F.upper p
      rw [he]
      simpa only [obs,u,Equiv.symm_apply_apply] using eq.symm
  simpa using Nat.card_le_card_of_surjective f surj

end Chart
end Submission.Obl.Piccirillo__shearedDoubleZeroExact
