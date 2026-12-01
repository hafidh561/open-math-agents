import OMAStatements.S_oeis_a271804

open OMA.S_oeis_a271804 PowerSeries

namespace Scale401

def transitions : Array (Array (Array ℕ)) := #[
  #[#[0, 1, 1, 1, 2, 3, 3, 4], #[1, 1, 1, 1, 4, 4, 4, 4], #[0, 5, 6, 1, 3, 7, 8, 9], #[0, 1, 1, 1, 2, 3, 3, 4], #[1, 1, 1, 1, 4, 4, 4, 4], #[1, 5, 1, 1, 10, 11, 4, 10], #[1, 1, 6, 1, 12, 4, 13, 12], #[1, 5, 1, 14, 10, 15, 16, 8], #[1, 1, 6, 14, 12, 16, 17, 7], #[1, 5, 6, 1, 9, 11, 13, 9], #[1, 5, 1, 1, 10, 11, 4, 10], #[0, 5, 1, 14, 17, 10, 18, 8], #[1, 1, 6, 1, 12, 4, 13, 12], #[0, 1, 6, 14, 15, 18, 12, 7], #[1, 1, 1, 14, 4, 16, 16, 19], #[0, 5, 1, 1, 17, 7, 3, 10]],
  #[#[1, 1, 1, 14, 4, 16, 16, 19], #[0, 1, 6, 1, 15, 3, 8, 12], #[0, 1, 1, 14, 2, 18, 18, 19], #[1, 5, 6, 14, 9, 15, 17, 16]]]

def outputs : Array Bool := #[true, false, false, false, true, false, false, true, true, true, true, false, true, false, false, false, true, false, false, true]

def lit (q : ℕ) := outputs[q]?.getD false

def code (t x y : Bool) := 4 * t.toNat + 2 * x.toNat + y.toNat

def go (q : ℕ) (t x y : Bool) : ℕ :=
  (((transitions[q / 16]?.getD #[])[q % 16]?.getD #[])[code t x y]?).getD 0

def digit (n : ℕ) (b : Bool) : ℕ := 2 * n + b.toNat

def prev (n : ℕ) : ℕ := if n = 0 then 1 else n - 1

lemma digit_half (n : ℕ) (b : Bool) : digit n b / 2 = n := by
  cases b <;> simp [digit] <;> omega

lemma digit_parity (n : ℕ) (b : Bool) : (digit n b % 2 == 1) = b := by
  cases b <;> simp [digit] <;> omega

lemma digit_zero (n : ℕ) (b : Bool) : (digit n b == 0) = ((n == 0) && !b) := by
  cases b <;> simp [digit]

lemma digit_next (n : ℕ) (b : Bool) :
    digit n b + 1 = digit (if b then n + 1 else n) (!b) := by
  cases b <;> simp [digit] <;> omega

lemma digit_prev (n : ℕ) (b : Bool) :
    prev (digit n b) = digit (if b || (n == 0) then n else prev n) (!b) := by
  cases n <;> cases b <;> simp [digit, prev] <;> omega

def address : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | w + 1, t, x, y => go (address w (t / 2) (x / 2) (y / 2)) (t % 2 == 1) (x % 2 == 1) (y % 2 == 1)

lemma address_digit (w t x y : ℕ) (bt bx by' : Bool) :
    address (w + 1) (digit t bt) (digit x bx) (digit y by') =
      go (address w t x y) bt bx by' := by
  simp only [address, digit_half, digit_parity]

structure Local where
  c : ℕ
  next : ℕ
  left : ℕ
  right : ℕ
  down : ℕ
  up : ℕ
  zx : Bool
  zy : Bool
  zt : Bool
  deriving DecidableEq, Inhabited

def position (w t x y : ℕ) : Local :=
  ⟨address (w + 1) t x y, address (w + 1) (t + 1) x y,
   address (w + 1) t (prev x) y, address (w + 1) t (x + 1) y,
   address (w + 1) t x (prev y), address (w + 1) t x (y + 1), x == 0, y == 0, t == 0⟩

def descend (g : Local) (t x y : Bool) : Local :=
  ⟨go g.c t x y, go (if t then g.next else g.c) (!t) x y,
   go (if x || g.zx then g.c else g.left) t (!x) y,
   go (if x then g.right else g.c) t (!x) y,
   go (if y || g.zy then g.c else g.down) t x (!y),
   go (if y then g.up else g.c) t x (!y),
   g.zx && !x, g.zy && !y, g.zt && !t⟩

lemma position_digit (w t x y : ℕ) (bt bx by' : Bool) :
    position (w + 1) (digit t bt) (digit x bx) (digit y by') =
      descend (position w t x y) bt bx by' := by
  simp only [position, descend, digit_next, digit_prev, digit_zero, address_digit]
  cases bt <;> cases bx <;> cases by' <;> by_cases hx : x = 0 <;> by_cases hy : y = 0 <;>
    simp [hx, hy]

def localRule (r : ℕ) (c l h d u : Bool) : Bool :=
  r.testBit (c.toNat + 2 * (l.toNat + h.toNat + d.toNat + u.toNat))

def valid (s : Local) : Prop :=
  (s.zt = true → lit s.c = (s.zx && s.zy)) ∧
  lit s.next = localRule 401 (lit s.c) (lit s.left) (lit s.right) (lit s.down) (lit s.up) ∧
  lit s.next = localRule 409 (lit s.c) (lit s.left) (lit s.right) (lit s.down) (lit s.up)

instance (s : Local) : Decidable (valid s) := by unfold valid; infer_instance

def windows : Array (Array ℕ) := #[
  #[7550829632, 5402297441, 6477086817, 4329604225, 3325135874, 1210192035, 2286028995, 137497636, 5403346049, 1211240452, 1212289060, 138547236, 6477087873, 2286029828, 2286030884, 3394443360],
  #[1073775845, 2182086918, 39884065, 3463716867, 1144300583, 2458979368, 109157417, 1112572992, 1107330145, 34635873, 34636929, 1181846562, 143788067, 2182125632, 33588321, 2182119521],
  #[2251399202, 136455203, 1108378753, 2182120577, 3255862336, 1411518499, 2286290979, 1242596673, 1074824549, 34641217, 1446121514, 1151674539, 339879972, 105000394, 2182284673, 2182088102],
  #[39880065, 2286324780, 147197988, 2562797773, 147952076, 138553508, 146936004, 540544036, 1075263973, 470844929, 202544398, 1580744746, 1185161263, 272934960, 285588520, 35063297],
  #[2631927334, 207783150, 2701691948, 314806320, 2389815345, 454279207, 169018657, 1096037, 48235942, 386318377, 76849195, 309404717, 114404393, 1186040834, 144836803, 138546180],
  #[1246959712, 48234758, 1324621859, 310447144, 38836288, 112304162, 2251404290, 136458403, 137498628, 2320701536, 47333, 2389984291, 70556711, 108114978, 1413615780, 1447170058],
  #[1654990891, 608316458, 1246791200, 1074215237, 470843969, 1421428785, 1192501418, 279266354, 287680552, 168854849, 373442602, 77930539, 2286293188, 2286325772, 2563223597, 148443180],
  #[2182289888, 34014785, 2631926150, 2770744367, 418623538, 2389818572, 449038375, 34801025, 153522220, 410071085, 541593636, 105393194, 541200836, 202540654, 407480368, 642060496],
  #[453362131, 1320258609, 1159014439, 346440739, 104340522, 642027568, 587579443, 484443686, 554208300, 415475760, 255373361, 588595239, 138940868, 550604844, 407474352, 650448944],
  #[306810928, 453492787, 2251568175, 351678499, 2562800680, 545360940, 1522149, 507002922, 514083887, 281356336, 419937320, 339873956, 138809540, 373440522, 77941931, 151425036],
  #[422654157, 580176939, 322413613, 618212393, 173054496, 473413, 347685937, 118758442, 278185010, 39000544, 484442502, 620114991, 317957170, 243383340, 388417577, 1319378947],
  #[145098787, 151424044, 242331697, 112309250, 173217888, 245646371, 2389979139, 337784867, 372391978, 111419439, 250884131, 1595154474, 1112742368, 1425420323, 411122728, 143199276],
  #[348530724, 616112162, 405385266, 648349746, 589678643, 556306476, 581258283, 2390277164, 2320538144, 85269543, 2493924387, 607263786, 611922978, 455591987, 508053546, 423079981],
  #[207787534, 520667177, 513297455, 557360177, 420822480, 286604336, 116667439, 420723760, 246531121, 118767786, 251772108, 521420842, 252230700, 647268402, 304718898, 245641219],
  #[612965417, 522766377, 345130019, 150348835]]

def links : Array (Array ℕ) := #[
  #[506097522914230528, 795740792982538248, 796586334604755724, 795741901084099331, 1591200115485380623, 512290071573501975, 506128429886676509, 795741884291619354, 795740797277505544, 795740793369928226, 795740797664895522, 795741901471488538, 796586338899723020, 796586334992144931, 796586339287112227, 515139906928842788],
  #[3255024090760226855, 3761405300627675694, 807891504958413338, 3973904420749383716, 4484807029008447527, 4991188238874984238, 5497569447835617094, 526364035157399575, 795740793369928226, 795742193529264666, 795741901471488538, 1608651834628575312, 512321107007184468, 506188035442810397, 795742232183970330, 796586334992144931],
  #[1591279589560244825, 512321141366922836, 795740797664895522, 796586339287112227, 506097523302012964, 512325255945590807, 515135629141417501, 795833156641628706, 3255024318393493543, 795788080959855130, 7002077254848751655, 7523094287503090530, 795778185355205146, 3255094734382319465, 823044987097913891, 3761405558325713454],
  #[807845325470046746, 8029410372491352622, 806719425563204122, 8535856707118723440, 3781108853941738103, 795788080959855130, 807845325470046746, 8794134822501620250, 8875516653351872551, 8938250027757345306, 9259258423449042714, 8875574699834877991, 9548619126207484002, 9693292837536874266, 10055000336365993847, 10091171532364192282],
  #[10174531427701299758, 9263779615262457626, 10191138193629190702, 10488760912930488090, 10778402064285376112, 11140102928561968745, 836714102768933402, 3255151028518668137, 3792086545537178231, 11791164109620791110, 7541461908417979812, 8551681118987514281, 5497569881627313990, 1608652234060533840, 526394855842717268, 795742193529264666],
  #[553983767247132695, 3792086622846589559, 4012748066319308823, 5022150786965520247, 526454633197542996, 1608731424667556532, 1591279980402268761, 512380514994822740, 795742232183970330, 515300787813817885, 3255151144482785129, 3974065069706124829, 4484944863098934889, 1608731446142393012, 795833156641628706, 7002077482482018343],
  #[7523187745991451490, 7002089624354572137, 526399219529488407, 8875516425718605863, 8938250319815121434, 13816688773025568956, 8917174722271782951, 14178390188180664660, 10055000598358998903, 795900231145888282, 7002189679912699753, 7523166034931787172, 823044987097913891, 8029410630189390382, 8558937655208997232, 8032506902179486327],
  #[515195234697551389, 10091171863076674074, 10174531170003261998, 14684770829579803336, 14826908581766656340, 10174687300654406190, 11140103164785170025, 836555773094533658, 8056713750176602743, 8551619546336358825, 8794134839681489434, 8875587069340698473, 8938250027757345306, 9259276015635087130, 10485926371954081562, 9691623778885910298],
  #[15335832954715215430, 10790269823432595644, 4510702726865827879, 554144330304527956, 8875587404348147561, 9693312628746174234, 15407890548753143366, 10205212414912764535, 10218441816127576695, 10488741121721188122, 10780091206207610537, 4510804277072598633, 10091171532364192282, 10194234723317324407, 10485943964140125978, 9696127378513280794],
  #[10485946163163381530, 15552005736828999238, 9568681652886919880, 554144364664266324, 4991265204688928558, 10194234968130460279, 8875643363477047145, 8875687459906275177, 9548629395474307748, 9696107587303980826, 5010968753711038327, 795900231145888282, 836555773094533658, 7002189898956031849, 7523221010513175972, 8056713917680327287],
  #[8564285920288338345, 7541519083022624164, 8564910442892915113, 11766580562927044422, 526560186313809492, 8875643479441164137, 13816643130408115881, 8917245700901324649, 14185708537575141716, 554039180915187284, 10205212492222175863, 14664786578679356068, 14826939368092234068, 10194391098781604471, 11791164543412488006, 4012748281067673623],
  #[553979403560361556, 8056713994989738615, 10790224305369194153, 1608731605056182964, 554144734031453780, 4012908844125068884, 3974065301634358813, 512486068111089236, 7002190014920148841, 9548697565195229860, 4012908878484807252, 8917232996388055079, 553948582875043863, 553983552498767895, 5022227752779464567, 8032507146992622199],
  #[806755709446920730, 16164365420328999604, 14834226931161133396, 14178420974506242388, 15407890617472620102, 10218441571314440823, 7523223209536431524, 10191294324280334894, 506293588559076893, 4510840560956315241, 515300555885583901, 7002089959362021225, 16164365441803836084, 15552005805548475974, 8875687124898826089, 8564848870241759657],
  #[9263762023076413210, 5522153428321060678, 9575369518261820068, 10780179167137832617, 9263761735313604378, 9696107299541171994, 9548697401986472612, 10488740833958379290, 10790224180815142569, 8917301775994341225, 10205368622873320055, 8917345756459452265, 10218597946778720887, 14185739323900719444, 14834257717486711124, 4012909247851994708],
  #[11766580129135347526, 5522153862112757574, 512486033751350868, 553979437920099924]]

abbrev Index := Fin 228

def unpack (x : ℕ) : Local :=
  ⟨x &&& 31, (x >>> 5) &&& 31, (x >>> 10) &&& 31, (x >>> 15) &&& 31,
   (x >>> 20) &&& 31, (x >>> 25) &&& 31, x.testBit 30, x.testBit 31, x.testBit 32⟩

def window (i : Index) : Local := unpack (((windows[i.val / 16]?.getD #[])[i.val % 16]?).getD 0)

def link (i : Index) (t x y : Bool) : Index :=
  ⟨((((links[i.val / 16]?.getD #[])[i.val % 16]?.getD 0) >>> (8 * code t x y)) &&& 255) % 228,
    Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
lemma certificate : ∀ i : Index, valid (window i) ∧
    ∀ t x y : Bool, window (link i t x y) = descend (window i) t x y := by
  decide +kernel

lemma at_origin : position 0 0 0 0 = window 0 := by decide

lemma decomposes (n : ℕ) : digit (n / 2) (n % 2 == 1) = n := by
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h <;> simp [digit, h] <;> omega

lemma covered (w t x y : ℕ) (ht : t < 2 ^ w) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    ∃ i, position w t x y = window i := by
  induction w generalizing t x y with
  | zero =>
    simp only [pow_zero] at ht hx hy
    obtain rfl : t = 0 := by omega
    obtain rfl : x = 0 := by omega
    obtain rfl : y = 0 := by omega
    exact ⟨0, at_origin⟩
  | succ w ih =>
    simp only [pow_succ] at ht hx hy
    obtain ⟨i, hi⟩ := ih (t / 2) (x / 2) (y / 2) (by omega) (by omega) (by omega)
    refine ⟨link i (t % 2 == 1) (x % 2 == 1) (y % 2 == 1), ?_⟩
    have h := position_digit w (t / 2) (x / 2) (y / 2) (t % 2 == 1) (x % 2 == 1) (y % 2 == 1)
    rw [decomposes, decomposes, decomposes, hi, ← (certificate i).2] at h
    exact h

lemma address_stable (w t x y : ℕ) (ht : t < 2 ^ w) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    address (w + 1) t x y = address w t x y := by
  induction w generalizing t x y with
  | zero =>
    simp only [pow_zero] at ht hx hy
    have : t = 0 := by omega
    have : x = 0 := by omega
    have : y = 0 := by omega
    subst_vars
    decide
  | succ w ih =>
    simp only [pow_succ] at ht hx hy
    change go (address (w + 1) (t / 2) (x / 2) (y / 2)) _ _ _ = go (address w _ _ _) _ _ _
    rw [ih (t / 2) (x / 2) (y / 2) (by omega) (by omega) (by omega)]

lemma address_wider (w u t x y : ℕ) (hu : w ≤ u) (ht : t < 2 ^ w) (hx : x < 2 ^ w)
    (hy : y < 2 ^ w) : address u t x y = address w t x y := by
  induction u, hu using Nat.le_induction with
  | base => rfl
  | succ u hu ih =>
    have hpow : 2 ^ w ≤ (2 : ℕ) ^ u := Nat.pow_le_pow_right (by decide) hu
    rw [address_stable u t x y (by omega) (by omega) (by omega), ih]

def value (t x y : ℕ) := lit (address (t + x + y + 1) t x y)

lemma at_width (w t x y : ℕ) (ht : t < 2 ^ w) (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    value t x y = lit (address w t x y) := by
  unfold value
  by_cases h : w ≤ t + x + y + 1
  · rw [address_wider w _ _ _ _ h ht hx hy]
  · have hb := Nat.lt_two_pow_self (n := t + x + y + 1)
    rw [address_wider (t + x + y + 1) w _ _ _ (by omega) (by omega) (by omega) (by omega)]

lemma natural_law (r t x y : ℕ) (hr : r = 401 ∨ r = 409) :
    (t = 0 → value t x y = decide (x = 0 ∧ y = 0)) ∧
    value (t + 1) x y = localRule r (value t x y) (value t (prev x) y) (value t (x + 1) y)
      (value t x (prev y)) (value t x (y + 1)) := by
  let w := t + x + y + 2
  have hw : t + x + y + 2 < 2 ^ w := Nat.lt_two_pow_self
  obtain ⟨i, hi⟩ := covered w t x y (by omega) (by omega) (by omega)
  have h := (certificate i).1
  rw [← hi] at h
  simp only [valid, position] at h
  have hpow : t + x + y + 2 < 2 ^ (w + 1) := by rw [pow_succ]; omega
  have hpx : prev x ≤ x + 1 := by unfold prev; split <;> omega
  have hpy : prev y ≤ y + 1 := by unfold prev; split <;> omega
  rw [at_width (w + 1) t x y (by omega) (by omega) (by omega),
    at_width (w + 1) (t + 1) x y (by omega) (by omega) (by omega),
    at_width (w + 1) t (prev x) y (by omega) (by omega) (by omega),
    at_width (w + 1) t (x + 1) y (by omega) (by omega) (by omega),
    at_width (w + 1) t x (prev y) (by omega) (by omega) (by omega),
    at_width (w + 1) t x (y + 1) (by omega) (by omega) (by omega)]
  constructor
  · intro ht
    have h0 := h.1 (by simp [ht])
    cases x <;> cases y <;> simpa using h0
  · rcases hr with rfl | rfl
    · exact h.2.1
    · exact h.2.2

def plane (t : ℕ) (x y : ℤ) := value t x.natAbs y.natAbs

lemma plane_zero (x y : ℤ) : plane 0 x y = decide (x = 0 ∧ y = 0) := by
  simpa [plane] using (natural_law 401 0 x.natAbs y.natAbs (Or.inl rfl : 401 = 401 ∨ 401 = 409)).1 rfl

lemma neighbors (x : ℤ) :
    ((x - 1).natAbs = prev x.natAbs ∧ (x + 1).natAbs = x.natAbs + 1) ∨
    ((x + 1).natAbs = prev x.natAbs ∧ (x - 1).natAbs = x.natAbs + 1) := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · right
    have a := Int.ofNat_natAbs_of_nonpos (show x ≤ 0 by omega)
    have b := Int.ofNat_natAbs_of_nonpos (show x + 1 ≤ 0 by omega)
    have c := Int.ofNat_natAbs_of_nonpos (show x - 1 ≤ 0 by omega)
    unfold prev; split <;> omega
  · decide
  · left
    have a := Int.natAbs_of_nonneg (show 0 ≤ x by omega)
    have b := Int.natAbs_of_nonneg (show 0 ≤ x + 1 by omega)
    have c := Int.natAbs_of_nonneg (show 0 ≤ x - 1 by omega)
    unfold prev; split <;> omega

lemma plane_step (r t : ℕ) (x y : ℤ) (hr : r = 401 ∨ r = 409) :
    plane (t + 1) x y = localRule r (plane t x y) (plane t (x - 1) y) (plane t (x + 1) y)
      (plane t x (y - 1)) (plane t x (y + 1)) := by
  unfold plane
  rw [(natural_law r t x.natAbs y.natAbs hr).2]
  unfold localRule
  rcases neighbors x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases neighbors y with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1, h2, h3, h4] <;> ac_rfl

def gridRows (t : ℕ) (f : ℤ → ℤ → Bool) : List (List Bool) :=
  (List.range (2 * t + 1)).map fun (j : ℕ) =>
    (List.range (2 * t + 1)).map fun (i : ℕ) => f ((i : ℤ) - ↑t) ((j : ℤ) - ↑t)

def background (r : ℕ) : ℕ → Bool
  | 0 => false
  | t + 1 => applyRule r (background r t) (background r t) (background r t)
      (background r t) (background r t)

lemma applyRule_eq_localRule (r : ℕ) (c n s w e : Bool) :
    applyRule r c n s w e = localRule r c w e n s := by
  unfold applyRule localRule; congr 1; omega

lemma outside (r t : ℕ) (hr : r = 401 ∨ r = 409) (x y : ℤ)
    (h : x < -(t : ℤ) ∨ (t : ℤ) < x ∨ y < -(t : ℤ) ∨ (t : ℤ) < y) :
    plane t x y = background r t := by
  induction t generalizing x y with
  | zero => rw [plane_zero]; simp [background]; omega
  | succ t ih =>
    simp only [Nat.cast_succ] at h
    rw [plane_step r t x y hr, ih x y (by omega), ih (x - 1) y (by omega),
      ih (x + 1) y (by omega), ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    rw [background]
    exact (applyRule_eq_localRule r _ _ _ _ _).symm

lemma getD_map_range {α : Type} (n : ℕ) (f : ℕ → α) (i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD, hi]

lemma getCell_gridRows (t : ℕ) (bg : Bool) (f : ℤ → ℤ → Bool)
    (hout : ∀ u v : ℤ, u < -(t : ℤ) ∨ (t : ℤ) < u ∨ v < -(t : ℤ) ∨ (t : ℤ) < v → f u v = bg)
    (x y : ℤ) :
    getCell t (bg, gridRows t f) x y = f x y := by
  unfold getCell
  split_ifs with h
  · rcases h with ⟨hx1, hx2, hy1, hy2⟩
    have hiy : (y + ↑t).toNat < 2 * t + 1 := by omega
    have hix : (x + ↑t).toNat < 2 * t + 1 := by omega
    have hiy_eq : (((y + ↑t).toNat : ℤ) - ↑t) = y := by omega
    have hix_eq : (((x + ↑t).toNat : ℤ) - ↑t) = x := by omega
    unfold gridRows
    rw [getD_map_range _ _ _ _ hiy, getD_map_range _ _ _ _ hix, hix_eq, hiy_eq]
  · symm; apply hout; omega

lemma flatMap_pure_map {α β γ : Type} (xs : List α) (c : α → β) (f : β → γ) :
    List.map f (List.flatMap (fun a => [c a]) xs) = List.map (fun a => f (c a)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

lemma stages (r t : ℕ) (hr : r = 401 ∨ r = 409) :
    stageCfg r t = (background r t, gridRows t (plane t)) := by
  induction t with
  | zero =>
    simp [stageCfg, background, gridRows, plane_zero]
  | succ t ih =>
    rw [stageCfg, ih]
    have hg : getCell t (background r t, gridRows t (plane t)) = plane t := by
      funext x y; exact getCell_gridRows t (background r t) (plane t) (outside r t hr) x y
    dsimp only [stepCfg]
    rw [hg]
    refine Prod.ext rfl ?_
    simp only [List.bind_eq_flatMap, List.pure_def, flatMap_pure_map, gridRows]
    apply List.map_congr_left; intro iy _
    apply List.map_congr_left; intro ix _
    rw [plane_step r t _ _ hr]
    exact applyRule_eq_localRule r _ _ _ _ _

lemma count_map_range (n : ℕ) (g : ℕ → Bool) :
    (((List.range n).map g).count true : ℤ) = ∑ i ∈ Finset.range n, ((g i).toNat : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.count_append, Finset.sum_range_succ]
    simp only [List.map_cons, List.map_nil]
    push_cast
    rw [ih]
    cases g n <;> simp

lemma sum_map_range (n : ℕ) (g : ℕ → ℕ) :
    (Nat.cast (((List.range n).map g).sum) : ℤ) = ∑ i ∈ Finset.range n, (g i : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, Nat.cast_add, ih]
    simp

lemma sum_gridRows (t : ℕ) (f : ℤ → ℤ → Bool) :
    (Nat.cast (((gridRows t f).map fun row => row.count true).sum) : ℤ) =
      ∑ j ∈ Finset.range (2 * t + 1), ∑ i ∈ Finset.range (2 * t + 1),
        ((f ((i : ℤ) - ↑t) ((j : ℤ) - ↑t)).toNat : ℤ) := by
  unfold gridRows
  simp only [List.map_map, Function.comp_def]
  rw [sum_map_range]
  apply Finset.sum_congr rfl
  intro j _
  exact count_map_range (2 * t + 1) (fun i => f ((i : ℤ) - ↑t) ((j : ℤ) - ↑t))

lemma reflect_sum (t : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (2 * t + 1), f (((i : ℤ) - ↑t).natAbs) =
      2 * (∑ i ∈ Finset.range (t + 1), f i) - f 0 := by
  rw [show 2 * t + 1 = (t + 1) + t by omega, Finset.sum_range_add]
  have h₁ : ∑ i ∈ Finset.range (t + 1), f (((i : ℤ) - ↑t).natAbs) =
      ∑ i ∈ Finset.range (t + 1), f i := by
    rw [← Finset.sum_range_reflect f (t + 1)]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [Finset.mem_range] at hi
    congr 1
    have := Int.ofNat_natAbs_of_nonpos (show (i : ℤ) - ↑t ≤ 0 by omega)
    omega
  rw [h₁]
  have h₂ : ∑ i ∈ Finset.range t, f ((((t + 1 + i : ℕ) : ℤ) - ↑t).natAbs) =
      ∑ i ∈ Finset.range t, f (i + 1) := by
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    push_cast
    rw [show (t : ℤ) + 1 + i - ↑t = ↑(i + 1 : ℕ) by omega]
    rfl
  rw [h₂]
  have := Finset.sum_range_succ' f t
  omega

def span (b : Bool) (n : ℕ) := if b then 2 ^ n else 1

def pick (b : Bool) (f : Bool → ℤ) := if b then f false + f true else f false

def mix (u v : Bool) (f : ℕ → ℤ) (q : ℕ) :=
  pick v fun y => pick u fun x => f (go q true x y)

def total (n : ℕ) (u v : Bool) (f : ℕ → ℤ) : ℤ :=
  ∑ j ∈ Finset.range (span v n), ∑ i ∈ Finset.range (span u n),
    f (address n (2 ^ n - 1) i j)

def weight (q : ℕ) : ℤ := (lit q).toNat

def count (n : ℕ) (u v : Bool) := total n u v weight

lemma paired (k : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (2 * k), f i =
      ∑ i ∈ Finset.range k, (f (2 * i) + f (2 * i + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    omega

lemma span_split (b : Bool) (n : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ Finset.range (span b (n + 1)), f i =
      ∑ i ∈ Finset.range (span b n), pick b (fun bit => f (digit i bit)) := by
  cases b
  · simp [span, pick, digit]
  · simp only [span, ↓reduceIte, pick, digit, Bool.toNat_false,
      Bool.toNat_true, Nat.add_zero, pow_succ]
    rw [Nat.mul_comm, paired]

lemma total_step (n : ℕ) (u v : Bool) (f : ℕ → ℤ) :
    total (n + 1) u v f = total n u v (mix u v f) := by
  have ht : 2 ^ (n + 1) - 1 = digit (2 ^ n - 1) true := by
    have hp : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
    simp [digit, pow_succ]; omega
  unfold total
  rw [span_split v n]
  apply Finset.sum_congr rfl
  intro j _
  cases v <;> simp only [mix, pick, Bool.false_eq_true, ↓reduceIte, Finset.sum_add_distrib,
    span_split u n, ht, address_digit]
  all_goals first | rfl | rw [Finset.sum_add_distrib]

lemma small_go : ∀ q : Fin 20, ∀ t x y : Bool, go q.val t x y < 20 := by decide +kernel

lemma small_address (w t x y : ℕ) : address w t x y < 20 := by
  induction w generalizing t x y with
  | zero => change 0 < 20; decide
  | succ w ih => exact small_go ⟨_, ih (t / 2) (x / 2) (y / 2)⟩ _ _ _

def iterate (k : ℕ) (u v : Bool) : ℕ → ℤ :=
  match k with
  | 0 => weight
  | k + 1 => mix u v (iterate k u v)

def iterVec (k : ℕ) (u v : Bool) : List ℤ :=
  match k with
  | 0 => (List.range 20).map weight
  | k + 1 =>
    let prev := iterVec k u v
    (List.range 20).map (fun q => mix u v (fun s => prev.getD s 0) q)

lemma iterVec_eq (k : ℕ) (u v : Bool) :
    ∀ q < 20, (iterVec k u v).getD q 0 = iterate k u v q := by
  induction k with
  | zero =>
    intro q hq
    exact getD_map_range 20 weight q 0 hq
  | succ k ih =>
    intro q hq
    unfold iterVec iterate
    dsimp only
    rw [getD_map_range 20 _ q 0 hq]
    unfold mix
    congr 1; funext y; congr 1; funext x
    exact ih (go q true x y) (small_go ⟨q, hq⟩ true x y)

lemma shift_total (n k : ℕ) (u v : Bool) :
    count (n + k) u v = total n u v (iterate k u v) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [show n + (k + 1) = (n + 1) + k by omega, ih, total_step]
    rfl

set_option maxHeartbeats 4000000 in
lemma iter_vec_rec : ∀ u v : Bool,
    let v1 := iterVec 1 u v
    let v2 := iterVec 2 u v
    let v3 := iterVec 3 u v
    let v4 := iterVec 4 u v
    let v5 := iterVec 5 u v
    let v6 := iterVec 6 u v
    let v7 := iterVec 7 u v
    ∀ q : Fin 20, v7.getD q.val 0 = 9 * v6.getD q.val 0 - 23 * v5.getD q.val 0 + 3 * v4.getD q.val 0 + 40 * v3.getD q.val 0 - 12 * v2.getD q.val 0 - 16 * v1.getD q.val 0 := by
  decide +kernel

lemma iter_rec (u v : Bool) (q : Fin 20) :
    iterate 7 u v q.val = 9 * iterate 6 u v q.val - 23 * iterate 5 u v q.val + 3 * iterate 4 u v q.val + 40 * iterate 3 u v q.val - 12 * iterate 2 u v q.val - 16 * iterate 1 u v q.val := by
  simpa only [iterVec_eq _ u v q.val q.isLt] using iter_vec_rec u v q

lemma count_rec (n : ℕ) (u v : Bool) :
    count (n + 7) u v = 9 * count (n + 6) u v - 23 * count (n + 5) u v + 3 * count (n + 4) u v + 40 * count (n + 3) u v - 12 * count (n + 2) u v - 16 * count (n + 1) u v := by
  simp only [shift_total, total, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro x _
  exact iter_rec u v ⟨_, small_address n _ x y⟩

lemma reflect_square (t : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ j ∈ Finset.range (2 * t + 1), ∑ i ∈ Finset.range (2 * t + 1),
      f (((i : ℤ) - ↑t).natAbs) (((j : ℤ) - ↑t).natAbs) =
    4 * (∑ j ∈ Finset.range (t + 1), ∑ i ∈ Finset.range (t + 1), f i j) -
      2 * (∑ j ∈ Finset.range (t + 1), f 0 j) - 2 * (∑ i ∈ Finset.range (t + 1), f i 0) + f 0 0 := by
  rw [reflect_sum t (fun y => ∑ i ∈ Finset.range (2 * t + 1), f (((i : ℤ) - ↑t).natAbs) y)]
  have inner (y : ℕ) := reflect_sum t (fun i => f i y)
  simp only [inner]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

lemma count_eq (n : ℕ) (u v : Bool) :
    count n u v = ∑ j ∈ Finset.range (span v n), ∑ i ∈ Finset.range (span u n),
      ((value (2 ^ n - 1) i j).toNat : ℤ) := by
  have hpos : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
  unfold count total weight
  apply Finset.sum_congr rfl; intro j hj
  apply Finset.sum_congr rfl; intro i hi
  simp only [Finset.mem_range] at hi hj
  have hb (b : Bool) : span b n ≤ 2 ^ n := by cases b <;> simp [span, Nat.one_le_two_pow]
  rw [at_width n _ _ _ (by omega) (lt_of_lt_of_le hi (hb u)) (lt_of_lt_of_le hj (hb v))]

lemma count_eq_iterVec (k : ℕ) (u v : Bool) :
    count k u v = (iterVec k u v).getD 0 0 := by
  have h := shift_total 0 k u v
  rw [Nat.zero_add] at h
  rw [h]
  have su : span u 0 = 1 := by cases u <;> rfl
  have sv : span v 0 = 1 := by cases v <;> rfl
  unfold total
  rw [su, sv]
  simp only [Finset.sum_range_one, address]
  exact (iterVec_eq k u v 0 (by decide)).symm

lemma sampled_eq (n r : ℕ) (hr : r = 401 ∨ r = 409) : (countOn r (2 ^ n - 1) : ℤ) =
    4 * count n true true - 2 * count n false true - 2 * count n true false + count n false false := by
  have h : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
  unfold countOn
  rw [stages r _ hr]
  dsimp only
  rw [sum_gridRows]
  unfold plane
  rw [reflect_square (2 ^ n - 1) (fun i j => ((value (2 ^ n - 1) i j).toNat : ℤ))]
  simp only [count_eq, span, ↓reduceIte, Bool.false_eq_true, Finset.sum_range_one,
    show (2 : ℕ) ^ n - 1 + 1 = 2 ^ n by omega]

lemma sampled_fast (n r : ℕ) (hr : r = 401 ∨ r = 409) : (countOn r (2 ^ n - 1) : ℤ) =
    4 * (iterVec n true true).getD 0 0 - 2 * (iterVec n false true).getD 0 0 -
      2 * (iterVec n true false).getD 0 0 + (iterVec n false false).getD 0 0 := by
  rw [sampled_eq n r hr]
  simp only [count_eq_iterVec]

end Scale401


section Proof_a271804

lemma a_rec6 (n : ℕ) :
    (a (n + 7) : ℤ) = 9 * a (n + 6) - 23 * a (n + 5) + 3 * a (n + 4) +
      40 * a (n + 3) - 12 * a (n + 2) - 16 * a (n + 1) := by
  simp only [a, Scale401.sampled_eq _ 401 (Or.inl rfl), Scale401.count_rec n]
  ring

lemma a_init :
    (a 0 : ℤ) = 1 ∧ (a 1 : ℤ) = 4 ∧ (a 2 : ℤ) = 32 ∧ (a 3 : ℤ) = 164 ∧
    (a 4 : ℤ) = 744 ∧ (a 5 : ℤ) = 3196 ∧ (a 6 : ℤ) = 13376 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a, Scale401.sampled_fast 0 401 (Or.inl rfl)]; decide +kernel
  · rw [a, Scale401.sampled_fast 1 401 (Or.inl rfl)]; decide +kernel
  · rw [a, Scale401.sampled_fast 2 401 (Or.inl rfl)]; decide +kernel
  · rw [a, Scale401.sampled_fast 3 401 (Or.inl rfl)]; decide +kernel
  · rw [a, Scale401.sampled_fast 4 401 (Or.inl rfl)]; decide +kernel
  · rw [a, Scale401.sampled_fast 5 401 (Or.inl rfl)]; decide +kernel
  · rw [a, Scale401.sampled_fast 6 401 (Or.inl rfl)]; decide +kernel

noncomputable def radClosed (n : ℕ) : ℝ :=
  1 - 2 ^ (2 + n) + 4 ^ (1 + n) +
    ((2 : ℝ) ^ (-1 - (n : ℤ)) *
      (-(3 - Real.sqrt 17) ^ n * (-7 + Real.sqrt 17) -
        (3 + Real.sqrt 17) ^ n * (7 + Real.sqrt 17))) / Real.sqrt 17

lemma two_zpow_neg (n : ℕ) : (2 : ℝ) ^ (-1 - (n : ℤ)) = 1 / (2 * 2 ^ n) := by
  have heq : (-1 - (n : ℤ)) = -(((1 + n : ℕ) : ℤ)) := by omega
  rw [heq, zpow_neg, zpow_natCast, pow_add, pow_one, one_div]

lemma radClosed_alt (n : ℕ) :
    radClosed n = 1 - 2 ^ (2 + n) + 4 ^ (1 + n) +
      (((1 / 2 : ℝ) * (((3 - Real.sqrt 17) / 2) ^ n * -(-7 + Real.sqrt 17) -
        ((3 + Real.sqrt 17) / 2) ^ n * (7 + Real.sqrt 17))) / Real.sqrt 17) := by
  unfold radClosed
  rw [two_zpow_neg, div_pow, div_pow]
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  congr 1
  congr 1
  field_simp [h2]

lemma root_char (r : ℝ) (hr : r ^ 2 = 3 * r + 2) :
    r ^ 5 - 10 * r ^ 4 + 33 * r ^ 3 - 36 * r ^ 2 - 4 * r + 16 = 0 := by
  linear_combination (r ^ 3 - 7 * r ^ 2 + 14 * r - 8) * hr

set_option maxHeartbeats 4000000 in
lemma alg_a271804 (F : ℕ → ℤ)
    (hinit : F 0 = 1 ∧ F 1 = 4 ∧ F 2 = 32 ∧ F 3 = 164 ∧ F 4 = 744 ∧ F 5 = 3196 ∧ F 6 = 13376)
    (hrec6 : ∀ n, F (n + 7) = 9 * F (n + 6) - 23 * F (n + 5) + 3 * F (n + 4) +
      40 * F (n + 3) - 12 * F (n + 2) - 16 * F (n + 1)) :
    (∀ n, 0 < n → (F n : ℝ) = radClosed n) ∧
    (PowerSeries.mk F *
      ((1 - X) * (1 - 2 * X) * (1 - 4 * X) * (1 - 3 * X - 2 * X ^ 2)) =
      1 - 6 * X + 25 * X ^ 2 - 60 * X ^ 3 + 12 * X ^ 4 + 16 * X ^ 5) := by
  have f_rec5 : ∀ n, F (n + 6) = 10 * F (n + 5) - 33 * F (n + 4) + 36 * F (n + 3) +
      4 * F (n + 2) - 16 * F (n + 1) := by
    intro n
    induction n with
    | zero =>
      rcases hinit with ⟨_, v1, v2, v3, v4, v5, v6⟩
      norm_num [v1, v2, v3, v4, v5, v6]
    | succ n ih =>
      have h6 := hrec6 n
      have e7 : n + 1 + 6 = n + 7 := by omega
      have e6 : n + 1 + 5 = n + 6 := by omega
      have e5 : n + 1 + 4 = n + 5 := by omega
      have e4 : n + 1 + 3 = n + 4 := by omega
      have e3 : n + 1 + 2 = n + 3 := by omega
      have e2 : n + 1 + 1 = n + 2 := by omega
      rw [e7, e6, e5, e4, e3, e2]
      linarith [ih, h6]
  have recurrence5 : ∀ n, 5 < n →
      F n = 10 * F (n - 1) - 33 * F (n - 2) + 36 * F (n - 3) + 4 * F (n - 4) - 16 * F (n - 5) := by
    intro n hn
    simpa only [show n - 6 + 6 = n by omega, show n - 6 + 5 = n - 1 by omega,
      show n - 6 + 4 = n - 2 by omega, show n - 6 + 3 = n - 3 by omega,
      show n - 6 + 2 = n - 4 by omega, show n - 6 + 1 = n - 5 by omega] using f_rec5 (n - 6)
  refine ⟨?_, ?_⟩
  · intro n hn
    have hq2 : Real.sqrt 17 ^ 2 = (17 : ℝ) := Real.sq_sqrt (by norm_num)
    have hq0 : Real.sqrt 17 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    let u : ℝ := (3 - Real.sqrt 17) / 2
    let v : ℝ := (3 + Real.sqrt 17) / 2
    have hrad_uv : ∀ m : ℕ, radClosed m = 1 - 2 ^ (2 + m) + 4 ^ (1 + m) +
        ((1 / 2 : ℝ) * (u ^ m * -(-7 + Real.sqrt 17) - v ^ m * (7 + Real.sqrt 17))) *
          (Real.sqrt 17)⁻¹ := by
      intro m; rw [radClosed_alt, div_eq_mul_inv]
    have hr1 : u ^ 2 = 3 * u + 2 := by
      dsimp only [u]; linear_combination (1 / 4 : ℝ) * hq2
    have hr2 : v ^ 2 = 3 * v + 2 := by
      dsimp only [v]; linear_combination (1 / 4 : ℝ) * hq2
    have hc1 := root_char u hr1
    have hc2 := root_char v hr2
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases h : n < 6
      · rcases hinit with ⟨_, v1, v2, v3, v4, v5, _⟩
        have c1 : (F 1 : ℝ) = 4 := by exact_mod_cast v1
        have c2 : (F 2 : ℝ) = 32 := by exact_mod_cast v2
        have c3 : (F 3 : ℝ) = 164 := by exact_mod_cast v3
        have c4 : (F 4 : ℝ) = 744 := by exact_mod_cast v4
        have c5 : (F 5 : ℝ) = 3196 := by exact_mod_cast v5
        interval_cases n
        · rw [c1, radClosed_alt]; field_simp [hq0]; ring
        · have p3 : Real.sqrt 17 ^ 3 = 17 * Real.sqrt 17 := by rw [pow_succ, hq2]
          rw [c2, radClosed_alt]; field_simp [hq0]; ring_nf
          simp only [p3]; ring
        · have p3 : Real.sqrt 17 ^ 3 = 17 * Real.sqrt 17 := by rw [pow_succ, hq2]
          rw [c3, radClosed_alt]; field_simp [hq0]; ring_nf
          simp only [p3]; ring
        · have p3 : Real.sqrt 17 ^ 3 = 17 * Real.sqrt 17 := by rw [pow_succ, hq2]
          have p4 : Real.sqrt 17 ^ 4 = 289 := by linear_combination (Real.sqrt 17 ^ 2 + 17) * hq2
          have p5 : Real.sqrt 17 ^ 5 = 289 * Real.sqrt 17 := by rw [pow_succ, p4]
          rw [c4, radClosed_alt]; field_simp [hq0]; ring_nf
          simp only [p5, p3]; ring
        · have p3 : Real.sqrt 17 ^ 3 = 17 * Real.sqrt 17 := by rw [pow_succ, hq2]
          have p4 : Real.sqrt 17 ^ 4 = 289 := by linear_combination (Real.sqrt 17 ^ 2 + 17) * hq2
          have p5 : Real.sqrt 17 ^ 5 = 289 * Real.sqrt 17 := by rw [pow_succ, p4]
          rw [c5, radClosed_alt]; field_simp [hq0]; ring_nf
          simp only [p5, p3]; ring
      · let k := n - 6
        have hk : n = k + 6 := by dsimp [k]; omega
        have step_r : (F (k + 6) : ℝ) = 10 * F (k + 5) - 33 * F (k + 4) + 36 * F (k + 3) +
            4 * F (k + 2) - 16 * F (k + 1) := by
          exact_mod_cast f_rec5 k
        rw [hk, step_r,
          ih (k + 5) (by omega) (by omega),
          ih (k + 4) (by omega) (by omega),
          ih (k + 3) (by omega) (by omega),
          ih (k + 2) (by omega) (by omega),
          ih (k + 1) (by omega) (by omega)]
        simp only [hrad_uv,
          show 2 + (k + 6) = k + 8 by omega, show 2 + (k + 5) = k + 7 by omega,
          show 2 + (k + 4) = k + 6 by omega, show 2 + (k + 3) = k + 5 by omega,
          show 2 + (k + 2) = k + 4 by omega, show 2 + (k + 1) = k + 3 by omega,
          show 1 + (k + 6) = k + 7 by omega, show 1 + (k + 5) = k + 6 by omega,
          show 1 + (k + 4) = k + 5 by omega, show 1 + (k + 3) = k + 4 by omega,
          show 1 + (k + 2) = k + 3 by omega, show 1 + (k + 1) = k + 2 by omega, pow_add]
        linear_combination
          -((1 / 2 : ℝ) * -(-7 + Real.sqrt 17) * (Real.sqrt 17)⁻¹ * u ^ k * u) * hc1 +
          ((1 / 2 : ℝ) * (7 + Real.sqrt 17) * (Real.sqrt 17)⁻¹ * v ^ k * v) * hc2
  · have hd : mk F * ((1 - X) * (1 - 2 * X) * (1 - 4 * X) * (1 - 3 * X - 2 * X ^ 2)) =
        mk F * X ^ 0 + (-10 : ℤ) • (mk F * X ^ 1) + (33 : ℤ) • (mk F * X ^ 2) +
        (-36 : ℤ) • (mk F * X ^ 3) + (-4 : ℤ) • (mk F * X ^ 4) + (16 : ℤ) • (mk F * X ^ 5) := by
      simp only [zsmul_eq_mul]; push_cast; ring
    have hp : (1 - 6 * X + 25 * X ^ 2 - 60 * X ^ 3 + 12 * X ^ 4 + 16 * X ^ 5 : PowerSeries ℤ) =
        X ^ 0 + (-6 : ℤ) • X ^ 1 + (25 : ℤ) • X ^ 2 + (-60 : ℤ) • X ^ 3 +
        (12 : ℤ) • X ^ 4 + (16 : ℤ) • X ^ 5 := by
      simp only [zsmul_eq_mul]; push_cast; ring
    rw [hd, hp]
    ext n
    simp only [map_add, map_zsmul, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
    by_cases hn : n < 6
    · rcases hinit with ⟨v0, v1, v2, v3, v4, v5, _⟩
      interval_cases n <;> norm_num [zsmul_eq_mul, v0, v1, v2, v3, v4, v5]
    · have hr := recurrence5 n (by omega)
      simp only [if_pos (show 0 ≤ n by omega), Nat.sub_zero, zsmul_eq_mul,
        if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
        if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega),
        if_pos (show 5 ≤ n by omega),
        if_neg (show n ≠ 0 by omega), if_neg (show n ≠ 1 by omega),
        if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega),
        if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 5 by omega)]
      norm_num
      linarith only [hr]

end Proof_a271804

theorem OMA.solution : type_of% @OMA.S_oeis_a271804.main := by
  have halg := alg_a271804 (fun n => (a n : ℤ)) a_init a_rec6
  refine ⟨?_, fun n hn => ?_, halg.2⟩
  · intro n
    apply Int.ofNat.inj
    exact (Scale401.sampled_eq n 409 (Or.inr rfl)).trans
      (Scale401.sampled_eq n 401 (Or.inl rfl)).symm
  · simpa only [Int.cast_natCast, radClosed] using halg.1 n hn
