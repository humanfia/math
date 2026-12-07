import Submission.QFinalComputeData41

namespace Submission.Helpers

set_option maxRecDepth 100000
set_option exponentiation.threshold 5000

def phi41CertificatePrimeProduct : Nat :=
  50077633282690008557998189704093241100539324201023959774922013510212581413427895456594738844636764204314794220748545144584006026300977155437583621482392938366745242807889732251115370556477409454865178242435832855836661271771020264464572646276648069635131737032422840477706050501211616009278446494569586559045451620851472588864194800910698075612788418777554618943563761103855294397200493971976557227963050491168492814674599548574990767729276119057376280760464244256430037868192714870319591127094476789101724089572609877966993130482743338641991637494693445770904149577606602067621476966005528422023568059752396143077095895278519458316493288450907092557749529622611762255873728800801728872515817768483959289792366795443481669598382641492279931197352899062139386513325357461124760189717545305473477864092981666884851194052675998014130018096278165385725357205068755815972288700841303283369590437599326004759006404860795891053620952411686082037406666614307676849017098608595510690538608788043438582461484643496088145669827804495356196841474986045553052630971181490884709926133697687165060044501870451695589272212869987176176352582513497282743897597530330114204361798534319521073116568445380325780255370277973948710988356624815190290630487380158137573701722669144889288733103940645882550389446868891484166089977801581325194745010000783630677076274068983170323817829569828546079858489460798778154638890825832384077418504693838485564497262072770996227911526002481854628836335036922825273988665277715831527669009236755751569124224326654223704708099883709425084825385788325791051305079172041337553230137037412541972308528148386848820935780681939413122956682662400135063023714391424843524623149560070319435674402513521064754320039162538060032886206222228811810573022492026599757586642105041510962149800192250923713406444684346722205537964163581087909875038727514220668272842173468244770478070

def phi41CertificateBase : Nat :=
  phi41CertificatePrimeProduct ^ 2

def phi41CertificateModulus : Nat :=
  phi41CertificateBase ^ 1765

def phi41CertificateFactorExponent : Nat := 3530

def ofDigitsModStep (base modulus : Nat) (state : Nat × Nat)
    (digit : Nat) : Nat × Nat :=
  ((state.1 + state.2 * digit) % modulus,
    state.2 * base % modulus)

def ofDigitsModBlock (base modulus : Nat)
    (input : (Nat × Nat) × List Nat) : (Nat × Nat) × List Nat :=
  (((input.2.take 64).foldl (ofDigitsModStep base modulus) input.1),
    input.2.drop 64)

def ofDigitsModBlocks (base modulus : Nat) :
    Nat → (Nat × Nat) × List Nat → (Nat × Nat) × List Nat
  | 0, input => input
  | blockCount + 1, input =>
      ofDigitsModBlocks base modulus blockCount
        (ofDigitsModBlock base modulus input)

def ofDigitsMod (base modulus : Nat) (digits : List Nat) : Nat :=
  let blocked := ofDigitsModBlocks base modulus 28 ((0, 1), digits)
  (blocked.2.foldl (ofDigitsModStep base modulus) blocked.1).1 % modulus

def listChunks128Aux {α : Type*} :
    Nat → List α → List (List α) × List α
  | 0, values => ([], values)
  | chunkCount + 1, values =>
      let first := values.splitAt 128
      let rest := listChunks128Aux chunkCount first.2
      (first.1 :: rest.1, rest.2)

def listChunks128 {α : Type*} (values : List α) : List (List α) :=
  let chunks := listChunks128Aux 13 values
  chunks.1 ++ [chunks.2]

def listChunks8Aux {α : Type*} :
    Nat → List α → List (List α) × List α
  | 0, values => ([], values)
  | chunkCount + 1, values =>
      let first := values.splitAt 8
      let rest := listChunks8Aux chunkCount first.2
      (first.1 :: rest.1, rest.2)

def listChunks8 {α : Type*} (values : List α) : List (List α) :=
  let chunks := listChunks8Aux 5 values
  chunks.1 ++ [chunks.2]

def ofDigitsModChunks (base modulus : Nat) (chunks : List (List Nat)) : Nat :=
  (chunks.foldl (fun state chunk =>
    chunk.foldl (ofDigitsModStep base modulus) state) (0, 1)).1 % modulus

def powMod (base modulus exponent : Nat) : Nat :=
  if hzero : exponent = 0 then
    1 % modulus
  else
    let half := powMod base modulus (exponent / 2)
    let square := half * half % modulus
    if 2 ∣ exponent then square else base * square % modulus
termination_by exponent
decreasing_by omega

def powMod41 (base modulus : Nat) : Nat :=
  let p1 := base % modulus
  let p2 := p1 * p1 % modulus
  let p4 := p2 * p2 % modulus
  let p8 := p4 * p4 % modulus
  let p16 := p8 * p8 % modulus
  let p32 := p16 * p16 % modulus
  let p40 := p32 * p8 % modulus
  p40 * p1 % modulus

def powModLinear (base modulus : Nat) : Nat → Nat
  | 0 => 1 % modulus
  | exponent + 1 =>
      powModLinear base modulus exponent * base % modulus

def phi41CertificateFactor (p : Nat) : Nat :=
  powMod p 0 phi41CertificateFactorExponent

def phi41PowerChunks : List (List Nat) :=
  listChunks128 powerDigits1

def phi41PowerFoldState (modulus : Nat) : Nat → Nat × Nat
  | 0 => (0, 1)
  | chunkCount + 1 =>
      (phi41PowerChunks[chunkCount]!).foldl
        (ofDigitsModStep phi41CertificateBase modulus)
        (phi41PowerFoldState modulus chunkCount)

def phi41PowerSeed (modulus : Nat) : Nat :=
  (phi41PowerFoldState modulus 14).1 % modulus

def phi41ExpandedPowerChunks : List (List Nat) :=
  listChunks8 (powerDigits1.take 44)

def phi41ExpandedPowerFoldState (modulus : Nat) : Nat → Nat × Nat
  | 0 => (0, 1)
  | chunkCount + 1 =>
      (phi41ExpandedPowerChunks[chunkCount]!).foldl
        (ofDigitsModStep
          (powMod41 phi41CertificateBase modulus) modulus)
        (phi41ExpandedPowerFoldState modulus chunkCount)

def phi41ExpandedPowerSeed (modulus : Nat) : Nat :=
  (phi41ExpandedPowerFoldState modulus 6).1 % modulus

def phi41PowerCodesFromSeed (modulus seed : Nat) : Array Nat :=
  Array.ofFn fun i : Fin 43 =>
    powModLinear seed modulus i.1

def phi41ExpandedPowerCodesFromSeed (modulus seed : Nat) : Array Nat :=
  Array.ofFn fun i : Fin 43 =>
    powModLinear seed modulus i.1

def phi41PowerCodes (modulus : Nat) : Array Nat :=
  phi41PowerCodesFromSeed modulus (phi41PowerSeed modulus)

def phi41ExpandedPowerCodes (modulus : Nat) : Array Nat :=
  phi41ExpandedPowerCodesFromSeed modulus
    (phi41ExpandedPowerSeed modulus)

def phi41RowShiftCodes (modulus : Nat) : Array Nat :=
  Array.ofFn fun i : Fin 43 =>
    powModLinear phi41CertificateBase modulus (42 - i.1)

def phi41PrincipalShiftCodes (modulus : Nat) : Array Nat :=
  Array.ofFn fun i : Fin 43 =>
    powModLinear (powMod41 phi41CertificateBase modulus) modulus
      (42 - i.1)

def mulMod (modulus a b : Nat) : Nat :=
  a * b % modulus

def phi41RowCodeFrom (modulus : Nat) (powerCodes rowShiftCodes : Array Nat)
    (positive : Bool) (yDegree : Nat) : Nat :=
  (Array.range 43).foldl (fun row xDegree =>
    (row + mulMod modulus
      (mulMod modulus rowShiftCodes[xDegree]!
        (phi41CoeffPart positive xDegree yDegree))
      powerCodes[xDegree]!) % modulus) 0

def phi41RowCode (modulus : Nat) (positive : Bool) (yDegree : Nat) : Nat :=
  phi41RowCodeFrom modulus (phi41PowerCodes modulus)
    (phi41RowShiftCodes modulus) positive yDegree

def phi41PrincipalCodeFrom (modulus : Nat)
    (powerCodes expandedPowerCodes rowShiftCodes
      principalShiftCodes : Array Nat) (positive : Bool) : Nat :=
  (Array.range 43).foldl (fun total yDegree =>
    (total + mulMod modulus
      (mulMod modulus principalShiftCodes[yDegree]!
        (phi41RowCodeFrom modulus powerCodes rowShiftCodes positive yDegree))
      expandedPowerCodes[yDegree]!) % modulus) 0

def phi41PrincipalCodesFromSeeds (modulus powerSeed expandedPowerSeed : Nat) :
    Nat × Nat :=
  let powerCodes := phi41PowerCodesFromSeed modulus powerSeed
  let expandedPowerCodes :=
    phi41ExpandedPowerCodesFromSeed modulus expandedPowerSeed
  let rowShiftCodes := phi41RowShiftCodes modulus
  let principalShiftCodes := phi41PrincipalShiftCodes modulus
  (phi41PrincipalCodeFrom modulus powerCodes expandedPowerCodes
      rowShiftCodes principalShiftCodes true,
    phi41PrincipalCodeFrom modulus powerCodes expandedPowerCodes
      rowShiftCodes principalShiftCodes false)

def phi41PrincipalCodeFromSeeds (modulus powerSeed expandedPowerSeed : Nat)
    (positive : Bool) : Nat :=
  let powerCodes := phi41PowerCodesFromSeed modulus powerSeed
  let expandedPowerCodes :=
    phi41ExpandedPowerCodesFromSeed modulus expandedPowerSeed
  let rowShiftCodes := phi41RowShiftCodes modulus
  let principalShiftCodes := phi41PrincipalShiftCodes modulus
  phi41PrincipalCodeFrom modulus powerCodes expandedPowerCodes
    rowShiftCodes principalShiftCodes positive

def phi41PrincipalCodes (modulus : Nat) : Nat × Nat :=
  phi41PrincipalCodesFromSeeds modulus (phi41PowerSeed modulus)
    (phi41ExpandedPowerSeed modulus)

def phi41PrincipalCode (modulus : Nat) (positive : Bool) : Nat :=
  phi41PrincipalCodeFromSeeds modulus (phi41PowerSeed modulus)
    (phi41ExpandedPowerSeed modulus) positive

end Submission.Helpers
