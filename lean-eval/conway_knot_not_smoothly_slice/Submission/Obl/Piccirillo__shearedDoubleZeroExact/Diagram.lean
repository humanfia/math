import Submission.Obl.Piccirillo__shearedDoubleZeroExact.Tours
import Submission.Lib.BraidBands.KnotTarget

namespace Submission.Obl.Piccirillo__shearedDoubleZeroExact
open Submission.Lib.BraidLee Submission.Lib.LeeSaddles
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

abbrev word : List ℤ :=
  [-6, -7, -8, 5, 4, 3, -2, -3, -4, 3, 2, -1, -2, -3, 2, 1, 2, 7, 6, 5, 4, 7, 6, 5, 4, -3, -4, -5, -6, -7, 6, 5, 4, 3, -2, -3, -4, -5, -6, 5, 4, -1, 8, 7, -6, -7, -8, 7, 6, -2, 3, -4, -5, -6, -7, -4, -5, -6, -3, -4, -5, -5]

abbrev braid : KnotBraid where
  strands := 9
  word := word
  nonempty := by decide
  valid := by decide
  oneComponent := by
    intro p hp hq
    interval_cases p
    · exact ⟨0,by decide⟩
    · exact ⟨7,by decide⟩
    · exact ⟨5,by decide⟩
    · exact ⟨4,by decide⟩
    · exact ⟨8,by decide⟩
    · exact ⟨3,by decide⟩
    · exact ⟨2,by decide⟩
    · exact ⟨6,by decide⟩
    · exact ⟨1,by decide⟩

  three_le := Submission.Lib.BraidBands.three_le_closure (by decide) _

/-- Ports are numbered in source coordinates, nine per crossing. -/
abbrev flat : (Fin 62 × Fin 9) ≃ Fin 558 := finProdFinEquiv

abbrev crossing (j : Fin 62) : Crossing braid := j

def portIndex : Node braid ≃ Fin 558 := (portSource braid).symm.trans flat

def portCross (u : Fin 558) : Crossing braid := (flat.symm u).1

/-- Ten-bit fields store the two possible successors of every port. -/
def successor (bit : Bool) (u : Fin 558) : ℕ :=
  let table : ℕ := if bit then
    0x222301a210121f00a1d0022d86a2b8622985a27852258921188a0f8820d87a0b8721b8221981a178121580a13849ff841fd839fb831f982a097da077d2057ca037c201801ed7f9eb7f1e97e9e77e1f7791f5789f3781f1779ef7b9db7b1d97a9d77a1d5799e5749e3741e1739df731dd771c9769c7761c5759c3751d3701d16f9cf735bc6e9cb729b7721b5719b3711b1709c16b9ac6fdbd6a9bb6a1b96e1b6695a36d1a16c99f6c1af671ad669ab661a9659a769993691916898f6818d6799d6299b621996199761195651926057f6417d6397b6317862d895d9875d1855c9836096f6016d5f96b5f1695e97959977591625d573581715c15d5b96c56d595a9575a1675516554963541615395f5794b5714956947561455595550953501514f94f4f14d53139529375213551933511434c1414b93f4b13d4a93b4e9274e1254d93448d214c9314792f4711a4b52b461294a1154992444d114890f4811f4310a4751b42119419174590345101448ff440fd4390d3e90b3e1093d9073d105410f1408ef400ed3f8eb3f0fb3a0f9398f7390f5388f33c8df3c0dd3b8db3b0d93a8e9358e7350d2394e3340e1380cd378dc32cc9368c7360d7310c2354d3300d12f8cf338cc2ecb9328b7320b5318c52c8c32c0ae304bf2b0bd2f0a92e8b829ca52d8a32d0b32809e2c4af270ad268ab2a8a825c952989329091288a12389f2309d2288826c99260852588325081248901fc8f1f08d1e88b1e0762248721873210712086f2006d1f87d1a87b1a07919877190751d0611c85f1c05d1b85b1b06b160691586715052194631884f1804d1785c12c4916859118571105510853100511403d1383b1303912837120470d0450c8430c0410b83f0f82b0f0290e83809c250d835088330801e0c42f0702d0b0190a82805c150981309023040210381f0301d0281b06807060050580305001048118b00f8a80d8a00b89809
  else
    0x2223018048861f00a1d0022d86a2b8a61885a27852258921188a0f8362087a0b8721b8221981a178560480a13849ff7f610839fb831f982a097da07815f47ca037c201801ed7f9eb7a5fc7e9e77e1f77d5e4789f3781f1779ef7b9db765ec7a9d77a1d5799e5749e3785d0739df731dd771c9769c7715d8759c3751d3701d16f9cf6f1cd6e9cb729b7721b5719b36c5c4709c16b9bf6b1bd6a9bb6a1b96e1a56d9a36d1a16c99f6c19c6bdad669ab661a9659a7699a464d916898f6818d6799d6298866d996199761195651816497f6417d6397b6318b5e1895d9875d1855c9836096f6016d5f96b5f17a5a579599775917558973581715c15d5b95b5b1595a9575a1675515259563541615395f5794b5715a525475614555955509535013e5454f4f14d5313952937521464d533511434c1414b93f4b12a4f53b4e9274e1254d9234d1214c9314792f4712d4692b461294a11549913491114890f4811f4311d4291b42119419174591440d01448ff440fd4390d3e8f842d093d9073d105410f1409003bced3f8eb3f0fb3a0f9398e43dcf5388f33c8df3c0dd3b8ec36cd93a8e9358e7350e5348e3340e1380cd378cb370c9368c7360d7310d5308d3300d12f8cf338bb330b9328b7320b5318c52c8c32c0c12b8bf2b0bd2f0a92e8a72e0a52d8a32d0b3280b1278af270ad268ab2a8972a0952989329091288a12389f2309d2289b220992608525883250812487f2408f1f08d1e88b1e0891d8872187321071208801bc6d1f87d1a87b1a079198641dc751d0611c85f1c05d1b86c16c6b160691586715065148631884f1804d1784b1704916859118571104215453100511403d1383b1304a0e437120470d0450c8430c02e1043f0f82b0f0290e8270e0250d83508833080310782f0702d0b0190a8170a015098130901008c210381f0301d0281b0681801c050580305001048118b22a03c0d8a00b89809
  (table >>> (10 * u.val)) % 1024

def address (j : Crossing braid) (side : Bool) : Fin 558 :=
  flat (j, if side then rightStrand j else leftStrand j)

private theorem successor_checked : ∀ (v : Bool) (j : Fin 62) (k : Fin 9),
    (portIndex (portTarget braid (j, strandRoute (b := braid) (fun _ => v) j k))).val =
    successor v (flat (j,k)) := by decide +kernel

def chart : Chart braid 558 where
  index := portIndex
  cross := portCross
  jump := successor
  addr := address
  step_eq := by
    intro s u
    obtain ⟨⟨j,k⟩,rfl⟩ := flat.surjective u
    change (portIndex (resolutionPerm s (portSource braid (flat.symm (flat (j,k)))))).val = _
    rw [Equiv.symm_apply_apply,resolutionPerm_source (b := braid) s j k]
    have eq : portCross (flat (j,k)) = j := by simp [portCross]
    rw [eq]
    exact successor_checked (s j) j k
  addr_eq := by
    intro j side
    change portSource braid (flat.symm (flat _)) = _
    rw [Equiv.symm_apply_apply]
    cases side <;> rfl
  cross_addr := by intro j side; simp [portCross,address]
  distinct := by decide +kernel

/-- Decode a walk from its length and a little-endian sequence of ten-bit ports. -/
def ports : ℕ → ℕ → List (Fin 558)
  | 0, _ => []
  | len+1, data => Fin.ofNat 558 (data % 1024) :: ports len (data >>> 10)

def startFace : Face braid := ⟨[(crossing 51,false),(crossing 58,false)],[]⟩

end Submission.Obl.Piccirillo__shearedDoubleZeroExact
