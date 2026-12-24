module

public import Mathlib.Data.List.Dedup

@[expose] public section

namespace Allen

inductive Atom where
  | eqv | fwd (i : Fin 6) | rev (i : Fin 6)
  deriving DecidableEq, Repr
open Atom

def flip : Atom -> Atom
  | eqv => eqv
  | fwd i => rev i
  | rev i => fwd i

theorem flip_flip (a : Atom) : flip (flip a) = a := by
  cases a <;> rfl

def atoms : List Atom :=
  [eqv] ++ (List.finRange 6).map fwd ++ (List.finRange 6).map rev

-- Forward indices, in order: precedes, meets, overlaps,
-- during, starts, finishes.
def atom {α : Type} [LT α] [DecidableLT α] [DecidableEq α] (x y : Prod α α) : Atom :=
  let (l,r) := x
  let (s,t) := y
  if r < s then fwd 0 else if t < l then rev 0
  else if r = s then fwd 1 else if t = l then rev 1
  else if l = s then
    if r < t then fwd 4 else if t < r then rev 4 else eqv
  else if r = t then (if s < l then fwd 5 else rev 5)
  else if l < s then (if r < t then fwd 2 else rev 3)
  else (if t < r then rev 2 else fwd 3)

def intervals : List (Prod Nat Nat) :=
  (List.range 6).flatMap fun l =>
    ((List.range 6).filter (fun r => l < r)).map (fun r => (l,r))

abbrev Triangle := Prod Atom (Prod Atom Atom)

def code : Atom -> Nat
  | eqv => 0
  | fwd i => 1 + i.val
  | rev i => 7 + i.val

def index3 (t : Triangle) : Nat :=
  (code t.1 * 13 + code t.2.1) * 13 + code t.2.2

/-- The bit indexed by the three atom codes is checked against endpoint witnesses
in Geometry. A natural-number bitset keeps kernel lookup constant in the number
of listed triples. -/
def permits (t : Triangle) : Bool := (0x10002001001c00e007c04104010038004001000500020020008002000800200400821128502281140e40010008004007003801f00e00a0479e6811408a071001c003807c00e0010008010009404a1e79a045038400100040020010008004004004a0250128208681c100040020010008004002001003d01e80f407a1fff0404104700f801c002001000400080040070004001010001c821a070940200080008008002000e001000804003e1e87ffc7a0080040004002001001f0008004010007502281de797003e0007000801c0038004002004000800800201c4105f0003800200e0004002001001000400200100f807dfff01f000807c0020010008005000400100040010004001000400100040010004001 : Nat).testBit (index3 t)

def triangles : List Triangle :=
  atoms.flatMap fun a => atoms.flatMap fun b =>
    (atoms.filter fun c => permits (a,b,c)).map fun c => (a,b,c)

theorem atom_covered (a : Atom) : a ∈ atoms := by cases a <;> simp [atoms]

theorem triangle_flag (a b c : Atom) : (a,b,c) ∈ triangles ↔ permits (a,b,c) = true := by
  simp [triangles, atom_covered]

-- A prefix stores the images of the first k forward atoms.
def known : Atom -> Nat
  | eqv => 0
  | fwd i | rev i => i.val + 1

def applyTable (p : Array Atom) : Atom -> Atom
  | eqv => eqv
  | fwd i => p[i.val]?.getD eqv
  | rev i => flip (p[i.val]?.getD eqv)

/-- The surviving prefixes and their extension certificates. Each row for k
stores the k forward images in nibbles (24 bits per prefix). For each candidate
next atom, the separate certificate either indexes a matching next-stage prefix
or specifies a triangle on which that extension fails. Enumeration proves these
certificates cover every possible extension. -/
def stageSize : Nat → Nat
  | 0 => 0x1
  | 1 => 0xb
  | 2 => 0xf
  | 3 => 0x11
  | 4 => 0x23
  | 5 => 0x77
  | 6 => 0xfb
  | _ => 0

def stageWords : Nat → Nat
  | 0 => 0x0
  | 1 => 0xc00000b00000a000009000007000006000005000004000003000001000000
  | 2 => 0xcc0000bb0000aa000099000097000087000077000066000055000044000033000031000021000011000000
  | 3 => 0xccc000bbb000aaa000999000997000987000977000777000666000555000444000333000331000321000311000111000000
  | 4 => 0xcccc006ccc00bbbb005bbb00aaaa009aaa004aaa003aaa00a99900999900499900399900499700498700497700777700177700c66600666600b55500555500a44400944400444400344400a333009333004333003333004331004321004311007111001111000000
  | 5 => 0xccccc0c6ccc066ccc006ccc0bbbbb0b5bbb055bbb005bbb0aaaaa0b9aaa0a9aaa099aaa0c4aaa0b4aaa0a4aaa094aaa064aaa054aaa044aaa034aaa004aaa0c3aaa0a3aaa033aaa0ba9990aa99909a9990999990949990649990449990c39990b39990a39990939990639990539990439990339990039990949970649970449970649870949770649770449770777770c17770b17770a17770917770717770617770517770417770317770117770017770cc66606c66600c6660666660bb55505b55500b5550555550ca4440ba4440aa44409a44406a44405a44404a44403a44400a4440994440694440494440444440534440434440334440ca3330aa33303a3330c93330b93330a93330993330693330593330493330393330093330543330443330343330333330543310443310343310543210543110443110343110c71110b71110a7111097111077111067111057111047111037111017111007111011111000000
  | 6 => 0xcccccc6ccccc0ccccc6c6ccc666ccc606cccbbbbbb5bbbbb0bbbbb5b5bbb555bbb505bbbcaaaaabaaaaaaaaaaa9aaaaa6aaaaa5aaaaa4aaaaa3aaaaa0aaaaa9b9aaa6b9aaa4b9aaa9a9aaa6a9aaa4a9aaa999aaa699aaa499aaa4c4aaa4b4aaa4a4aaa494aaa464aaa454aaa444aaa434aaa404aaa5c3aaa4c3aaa3c3aaa5a3aaa4a3aaa3a3aaa533aaa433aaa333aaacba999aba9993ba999caa999aaa9993aa999c9a999a9a99939a999c99999b99999a999999999996999995999994999993999990999995949994949993949995649994649993649995449994449993449993c39993b39993a3999393999363999353999343999333999303999594997494997394997564997464997364997544997444997344997564987594977494977394977564977464977364977544977444977344977c77777b77777a777779777777777776777775777774777773777771777770777771c17771b17771a1777191777171777161777151777141777131777111777101777ccc666c6c666c0c666c66666666666066666bbb555b5b555b0b555b55555555555055555aca444aba444aaa444a9a444a6a444a5a444a4a444a3a444a0a444b99444a99444999444b69444a69444969444b49444a49444949444c44444b44444a44444944444644444544444444444344444044444c53444a53444353444c43444a43444343444c33444a33444333444bca333aca3339ca333baa333aaa3339aa333b3a333a3a33393a3339c93339b93339a9333999333969333959333949333939333909333954333654333454333944333644333444333934333634333434333c33333b33333a333339333336333335333334333333333330333339543316543314543319443316443314443319343316343314343316543219543116543114543119443116443114443119343116343114343117c71117b71117a7111797111777111767111757111747111737111717111707111c11111b11111a11111911111711111611111511111411111311111111111011111000000
  | _ => 0

def extensionWords : Nat → Nat
  | 0 => 0x89f89e89d89c0b789b89a8998988970b7896895
  | 1 => 0x8a316d16d16d16d16d16d16d16d16d16d16d16d16d8a216d16d16d16d16d16d16d16d16d16d16d16d16d8a116d16d16d16d16d16d16d16d16d16d16d16d16d8a016d16d16d16d16d16d16d16d16d16d16d16d89f89e89d16d16d16d16d16d16d16d16d16d16d16d16d16d89c16d16d16d16d16d16d16d16d16d16d16d16d16d89b16d16d16d16d16d16d16d16d16d16d16d16d16d89a16d16d16d16d16d16d16d16d16d16d16d16d16d89916d16d16d16d16d16d16d16d16d16d16d16d89889789616d16d16d16d16d16d16d16d16d16d16d16d16d895
  | 2 => 0x8a517a17a17a17a17a22417a17a17a17a17a22417a8a417a17a17a17a17a22417a17a17a17a2242242248a32242242242242242242242242242242242242248a217a17a22422422422417a17a22417a2242248a122422417a17a17a17a17a17a17a17a2242248a022422417a17a17a17a17a17a17a22422422489f22589e22422422422422422422422417a17a17a17a17a89d17a17a17a17a17a22417a22417a17a17a17a17a89c17a17a17a17a22422422422422417a17a22422489b22417a17a22422422422422417a17a22422422489a17a17a22422417a22417a17a17a17a17a17a89922422417a22417a22417a17a17a17a17a17a89822422417a22422422422422422422422422489722589622417a17a17a17a17a17a17a17a17a17a17a17a895
  | 3 => 0x8b71d51d51d51d51d58b61d51d51d51d51d56be1d58b51d51d51d51d51d58b41d51d51d51d56be6be6be8b38b26b76b76be6be8b18b06b76b76be6be6be8af8ae1d51d56be6be8ad8ac1d51d56be1d51d51d51d51d51d51d56a98ab6a927f27f1d51d51d51d51d51d51d51d56b78aa6b727f27f1d527f27f27f27f27f27f27f6b78a96b76b76b727f6be6be6be6be6be8a86be6be2876be6be8a76be8a61d51d51d51d51d58a51d51d51d51d51d56be1d58a41d51d51d51d51d58a31d51d51d51d56be6be6be8a28a11d51d56be6be8a089f1d51d56be6be6be89e89d1d51d56be6be89c89b1d51d56be1d51d51d56a927f27f6a91d589a1d51d51d51d51d51d51d56b727f27f6b71d58991d51d51d51d527f27f27f6b76b76b76b727f89827f27f27f27f6be6be6be6be6be8976be6be2876be6be8966be1d51d51d51d51d51d51d51d51d51d51d51d5895
  | 4 => 0x90b3763763763933763d13763763763933763d190a3763763763933769093763763763933769083769073763763933763763d13763763933763d13769063763763933763769053763763933769043d13d19033d13933763d13d13d13d13933763d13d19029019003933763d13d13d13d13933763d18ff8fe8fd8fc3933768fb8fa8f98f83933768f78f63d18f53d13933763d13d13d18f43933763d13d18f38f28f13933763d13d13d13d13933763d13d13d13d18f03933763d13d13d13d13933763d13d13d13d18ef3933768ee3d18ed3d13933763d18ec8eb8ea8e93933768e88e78e68e53933768e43683683688e33933768e23688e13683933763683763763761953933768e03761953763933763763763763768df3933778de3768dd3763933763763d13d13d13d13938dc3d13d13d13d13933d13d18db8da8d98d83938d78d68d58d48d33938d28d18d03763763763933768cf3763763763933768ce3d13763763763933768cd3763763763933763d13768cc3763763933763768cb3763763933768ca3763d13763763933763768c93763763933763d18c88c78c68c53931958c48c38c28c13931958c03d13d13d18bf3931958be3d18bd3d13933d13d13d13d13d13d13933d13d13d18bc3d13933d13d13d13d13d13d13933d13d18bb8ba8b93931953d18b83d18b73d13933763d13d13d18b63933763d18b58b48b38b23933768b18b08af8ae3933768ad3d13d13d13d13933763d18ac8ab8aa3933763d13d13d13d13d13933763d13d13d18a93933763d13683683683683933763688a88a78a63933763683763763763763933763768a51951953933763763763763763763933763768a48a38a23933773768a18a089f89e39389d89c89b89a8993938988973d13d13d13d13933d13d13d13d13d13938963d1376376376376393376376376376376393376895
  | 5 => 0x98f3eb3eb3eb3eb3eb98e3eb3eb3eb3eb3eb98d3db3eb3eb3eb3eb3eb98c3eb3eb3eb3eb3eb3db3eb3eb3eb3eb3eb3eb98b3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb98a3eb3eb3eb3eb3eb3eb3eb9893eb3eb3eb3eb3eb9883eb3eb3eb3eb9873eb3db3eb3eb3eb3eb3eb9863eb3eb3eb3eb3db3eb3eb3eb3eb3eb3eb3eb9853eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb9843eb3eb3eb3eb3eb9839829819803db3db97f97e97d97c3db3db97b3eb3eb3eb97a3db3db9793eb9783eb3eb3eb3eb3db3db3db9773db3db9763db9753db3db3db3db3eb3eb3eb9743db3db9733eb9723eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3db9713db3db3db3eb3eb3eb3eb3db3db3db3db3eb9703eb3eb3eb3eb3db3db3db3db3db3db3db3db96f3db3db3db3db3eb3eb3eb3db3db3db3db3eb96e3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb96d3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb96c3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb96b3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3db96a3db3db3db3eb3eb3eb3eb3eb3eb3eb3eb3eb9693eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb9689679663db3db3eb3db3db3db3db3db3db3db9659649633db3db3db3eb3eb3eb3eb3eb3eb3eb9629619603db3db3eb95f3eb95e3eb3eb3eb3eb3eb3eb95d3eb3eb3eb95c3eb95b3eb3eb3eb3eb3eb3eb95a1ef1ef3eb9593db9583db3eb3eb3db3db3db9573eb3eb3db9569559549533eb3eb95295195094f3eb3eb94e3db3db3db3db3eb3eb3db94d94c94b3eb3eb3db3eb3eb3eb3eb3eb3eb3eb94a9499483eb3eb3eb3eb3eb3eb3eb3eb3eb3eb9479469453eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb9441ef1ef3eb3db3eb3db3eb3eb3eb3eb3eb3eb9433eb3eb3eb3db3eb3db3eb3eb3eb3eb3eb3eb9421ef1ef3eb3db3db3db3db3eb3eb3db3db3db9413eb3eb3db3eb3eb3eb3eb3eb3eb3eb3db3db9403eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb93f3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3db3db93e3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb93d1ef1ef3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb93c3eb3eb3eb3ea3ea3ea3ea3eb3eb3ea93b93a9393eb3eb3ea3eb3eb3eb3eb3eb3eb3eb9389379363eb3eb3eb3eb3eb3eb3eb3eb3eb3eb9359349333eb3eb3eb3eb3eb3eb3eb3eb3eb3eb9328088083eb3eb3eb3eb3eb3eb3eb3eb3eb3eb93193092f3ec3ec3eb3eb3eb3eb3eb3eb3eb3eb92e92d92c3ec3ec3eb3eb3eb3eb3eb3eb3eb3eb92b92a9293ec3ec3eb92892792692589492492392292192089491f91e3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb91d3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb91c3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb91b3eb3eb3eb3eb3eb3eb3eb3eb3db3db3db3db91a3eb3db3db3db3db3db3db3db3db3db3db3db9193db3eb3eb3eb3eb3eb3eb3eb3db3db3db3db9183eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb9173eb3eb3eb3eb3eb3eb3eb3eb3db3db3db3db9163eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb9153eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb9143eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb9133eb9123eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb9113eb3eb3eb3eb3eb3db3eb3eb3eb3eb3eb3db9103eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb90f3eb3eb3eb3eb3eb90e3eb3eb3eb3eb3eb90d3eb90c3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb90b3eb3eb3eb3eb3eb3db3eb3eb3eb3eb3db3eb90a3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb9093eb3eb3eb3eb3eb9083eb3eb3eb3eb9073eb3eb9063eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb9053eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb9043eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3db9033db3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3db9023db3eb3eb3eb3eb3eb3eb3eb3eb3eb3db3eb9013eb3eb3eb3eb3eb3eb3db3eb3eb3eb3db3db9003db3eb3eb3db3db3db3db3eb3eb3db3db3eb8ff3eb3eb3eb3eb3eb3eb3db3eb3eb3eb3eb3eb8fe3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb8fd8fc8fb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb8fa8f98f83eb3eb3eb3eb3eb3eb3eb3eb3eb3db8f78f68f53eb3eb3db3db3db3db3eb3eb3db8f48f38f28f13eb3eb8f08ef8ee8ed3eb3eb8ec8eb3eb8ea3eb3eb3eb3eb3eb3eb8e93eb3eb3eb8e83db8e73db3eb3eb3db3db3db8e63eb3eb3db8e53eb8e43eb3eb3eb3eb3eb3eb8e33eb3eb3eb3eb8e28e18e03eb3eb3eb3eb3eb3eb3eb3eb3eb3eb8df8de8dd1ef1ef3eb3eb3eb3eb3eb3eb3eb3db8dc8db8da3eb3eb3db3db3db3db3eb3eb3db3eb3db3db8d93eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb8d81ef1ef3eb3eb3eb3eb3eb3eb3eb3eb3db3db8d71ef1ef3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb8d61ef1ef3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb8d53eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb8d43eb3eb3db3eb3db3eb3eb3eb3eb3eb3eb3eb8d33eb3eb3db3eb3db3eb3eb3eb3eb3db3db3db8d23eb3eb3db3db3db3db3eb3eb3db3eb3eb3eb8d13eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb8d03eb3eb8cf3eb8ce3eb3eb3eb3eb3eb3eb3eb8cd3eb3eb8cc3eb8cb3eb3eb3eb3eb3db3db3db8ca3eb3eb8c93db8c83db3eb3eb3db8c78c68c58c43eb3eb8c38c28c18c03eb3eb8bf3eb3eb3eb8be3eb3eb8bd3eb8bc3eb3eb3eb3eb3eb3eb3eb8bb3eb3eb8ba3eb8b93eb3eb3eb3eb3ea3ea3ea8b83eb3eb8b73ea8b63ea3eb3eb3ea3eb3eb3eb8083eb3eb8b53eb8083eb3eb3eb3eb3eb3eb3eb8b43ec3ec8b33eb8b23eb3eb3eb3eb3eb3eb3eb8b13ec3ec8b03eb8af3eb3eb3eb3eb3eb3eb3eb8ae3ec3ec8ad3eb8ac3eb3eb3eb3eb3eb3eb3eb3eb3eb8ab3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb8aa3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb8a93eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb8a83eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb8a73eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb8a63eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3db3db8a53db3eb3db3eb3eb3eb3eb3eb3eb3eb3db3db8a43db3eb3db3eb3eb3eb3eb3eb3eb3eb3db3db8a33db3eb3db3eb3eb3eb3eb3db3db3db3db3db8a23db3db3db3db3db3db3db3eb3eb3eb3eb3eb8a13eb3eb3eb3eb3eb3eb3eb8a089f89e89d89489c89b89a8998988948978963eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb3eb895
  | _ => 0

def readAtom (n : Nat) : Atom :=
  if n = 0 then .eqv else
    let i : Fin 6 := ⟨(n-1)%6, Nat.mod_lt _ (by decide)⟩
    if n < 7 then .fwd i else .rev i

def stageTable (k i : Nat) : Array Atom :=
  let word := (stageWords k >>> (24*i)) % (2^24)
  ((List.range k).map (fun j => readAtom ((word >>> (4*j)) % 16))).toArray

def stages (k : Nat) := (List.range (stageSize k)).map (stageTable k)

def nextCert (k i : Nat) (a : Atom) :=
  (extensionWords k >>> (12 * (13*i + code a))) % 4096

def readTriple (n : Nat) : Triangle :=
  (readAtom (n / 169), readAtom (n / 13 % 13), readAtom (n % 13))

def prefixCheck (k i : Nat) (v : Atom) : Bool :=
  let c := nextCert k i v
  let q := (stageTable k i).push v
  if c ≥ 2197 then
    decide (c-2197 < stageSize (k+1) ∧ stageTable (k+1) (c-2197) = q)
  else
    let (a,b,d) := readTriple c
    permits (a,b,d) && decide (max (known a) (max (known b) (known d)) ≤ k+1) &&
      !permits (applyTable q a,applyTable q b,applyTable q d)

def tables := stages 6
def idem := tables.filter fun p =>
  let f := applyTable p
  atoms.all fun a => f (f a) == f a

-- A bit at i records either orientation of forward atom i.
def mask (p : Array Atom) : Nat :=
  (List.finRange 6).foldl (fun n i =>
    if (atoms.map (applyTable p)).contains (fwd i)
    then n + 2^i.val else n) 0

/-- The mask list is certified in both directions by mask_mem_images. -/
def images : List Nat := [0, 1, 4, 8, 12, 13, 16, 17, 20, 24, 28, 29, 32, 33, 36, 40, 44, 45, 60, 61, 63]

def member (m : Nat) : Atom -> Bool
  | eqv => true
  | fwd i | rev i => m.testBit i.val

def equivMasks (m : Nat) : List Nat :=
  (List.range 64).filter fun e =>
    e != 0 && e != m && (e &&& m) == e &&
    triangles.all (fun (a,b,c) =>
      !(member m a && member m b && member m c &&
        member e a && member e b) || member e c)

end Allen
