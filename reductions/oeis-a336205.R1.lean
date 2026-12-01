import OMAStatements.S_oeis_a336205

/-!
# Reduction oeis-a336205.R1: finite range plus two tails

A336205 (Altug Alkan, 2020): every even integer `n` is a sum
`x^2*(x-1) + y^2*(y-1) + z^2*(z-1)` with `x, y, z ∈ ℤ`.

This reduction proves the claim for every even `n` with `|n| ≤ 340`
by an explicit witness table (each case closed by `norm_num`), and leaves
the two tails as hypotheses:

* `H1`: every even `n > 340` is represented;
* `H2`: every even `n < -340` is represented.

The finite part is fully checked inside this file; nothing about it is assumed.
Credit: @hafidh561
-/

namespace OMA.R_oeis_a336205_R1

def H1 : Prop :=
  ∀ n : ℤ, Even n → 340 < n →
    ∃ x y z : ℤ, x ^ 2 * (x - 1) + y ^ 2 * (y - 1) + z ^ 2 * (z - 1) = n

def H2 : Prop :=
  ∀ n : ℤ, Even n → n < -340 →
    ∃ x y z : ℤ, x ^ 2 * (x - 1) + y ^ 2 * (y - 1) + z ^ 2 * (z - 1) = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a336205.main := by
  intro h1 h2 n hn
  obtain ⟨m, hm⟩ := hn
  have hn2 : n = 2 * m := by omega
  rw [hn2]
  by_cases hlo : 2 * m < -340
  · exact h2 (2 * m) ⟨m, by ring⟩ hlo
  · by_cases hhi : 340 < 2 * m
    · exact h1 (2 * m) ⟨m, by ring⟩ hhi
    · have hm1 : (-170 : ℤ) ≤ m := by omega
      have hm2 : m ≤ 170 := by omega
      interval_cases m
      · exact ⟨158, 213, -238, by norm_num⟩
      · exact ⟨-189, 344, -323, by norm_num⟩
      · exact ⟨-48, 336, -335, by norm_num⟩
      · exact ⟨299, 553, -580, by norm_num⟩
      · exact ⟨98, 256, -260, by norm_num⟩
      · exact ⟨-158, 334, -321, by norm_num⟩
      · exact ⟨-397, 535, -448, by norm_num⟩
      · exact ⟨354, 363, -451, by norm_num⟩
      · exact ⟨82, 522, -522, by norm_num⟩
      · exact ⟨91, 110, -127, by norm_num⟩
      · exact ⟨-211, 372, -347, by norm_num⟩
      · exact ⟨334, 486, -533, by norm_num⟩
      · exact ⟨-88, 416, -414, by norm_num⟩
      · exact ⟨-193, 513, -503, by norm_num⟩
      · exact ⟨-80, 141, -131, by norm_num⟩
      · exact ⟨137, 243, -256, by norm_num⟩
      · exact ⟨102, 458, -459, by norm_num⟩
      · exact ⟨-36, 84, -81, by norm_num⟩
      · exact ⟨239, 240, -301, by norm_num⟩
      · exact ⟨85, 551, -551, by norm_num⟩
      · exact ⟨333, 502, -546, by norm_num⟩
      · exact ⟨791, 1108, -1228, by norm_num⟩
      · exact ⟨81, 217, -220, by norm_num⟩
      · exact ⟨-15, 58, -57, by norm_num⟩
      · exact ⟨191, 316, -337, by norm_num⟩
      · exact ⟨48, 233, -233, by norm_num⟩
      · exact ⟨-290, 447, -401, by norm_num⟩
      · exact ⟨4049, 6339, -6847, by norm_num⟩
      · exact ⟨-387, 570, -502, by norm_num⟩
      · exact ⟨121, 319, -324, by norm_num⟩
      · exact ⟨-94, 170, -159, by norm_num⟩
      · exact ⟨321, 343, -418, by norm_num⟩
      · exact ⟨238, 354, -386, by norm_num⟩
      · exact ⟨248, 348, -385, by norm_num⟩
      · exact ⟨-19, 33, -30, by norm_num⟩
      · exact ⟨-314, 496, -449, by norm_num⟩
      · exact ⟨-158, 632, -628, by norm_num⟩
      · exact ⟨136, 326, -333, by norm_num⟩
      · exact ⟨-352, 533, -475, by norm_num⟩
      · exact ⟨131, 331, -337, by norm_num⟩
      · exact ⟨-34, 201, -200, by norm_num⟩
      · exact ⟨-92, 207, -200, by norm_num⟩
      · exact ⟨-16, 33, -31, by norm_num⟩
      · exact ⟨175, 354, -367, by norm_num⟩
      · exact ⟨245, 476, -496, by norm_num⟩
      · exact ⟨-13, 24, -22, by norm_num⟩
      · exact ⟨-373, 555, -491, by norm_num⟩
      · exact ⟨-56, 423, -422, by norm_num⟩
      · exact ⟨-1, 11, -11, by norm_num⟩
      · exact ⟨-198, 485, -473, by norm_num⟩
      · exact ⟨-17, 22, -17, by norm_num⟩
      · exact ⟨5, 13, -13, by norm_num⟩
      · exact ⟨76, 197, -200, by norm_num⟩
      · exact ⟨-169, 509, -502, by norm_num⟩
      · exact ⟨-193, 467, -455, by norm_num⟩
      · exact ⟨-176, 248, -213, by norm_num⟩
      · exact ⟨338, 557, -595, by norm_num⟩
      · exact ⟨-4, 2, -5, by norm_num⟩
      · exact ⟨-112, 189, -174, by norm_num⟩
      · exact ⟨90, 138, -149, by norm_num⟩
      · exact ⟨118, 152, -172, by norm_num⟩
      · exact ⟨37, 99, -100, by norm_num⟩
      · exact ⟨-87, 409, -407, by norm_num⟩
      · exact ⟨29, 109, -109, by norm_num⟩
      · exact ⟨-22, 105, -104, by norm_num⟩
      · exact ⟨-36, 219, -218, by norm_num⟩
      · exact ⟨57, 101, -106, by norm_num⟩
      · exact ⟨119, 169, -186, by norm_num⟩
      · exact ⟨276, 544, -566, by norm_num⟩
      · exact ⟨20, 39, -40, by norm_num⟩
      · exact ⟨24, 82, -82, by norm_num⟩
      · exact ⟨-366, 487, -404, by norm_num⟩
      · exact ⟨-51, 368, -367, by norm_num⟩
      · exact ⟨168, 299, -315, by norm_num⟩
      · exact ⟨96, 418, -419, by norm_num⟩
      · exact ⟨14, 37, -37, by norm_num⟩
      · exact ⟨67, 243, -244, by norm_num⟩
      · exact ⟨104, 203, -211, by norm_num⟩
      · exact ⟨-14, 53, -52, by norm_num⟩
      · exact ⟨-115, 346, -341, by norm_num⟩
      · exact ⟨-87, 207, -201, by norm_num⟩
      · exact ⟨437, 442, -553, by norm_num⟩
      · exact ⟨436, 482, -579, by norm_num⟩
      · exact ⟨283, 472, -503, by norm_num⟩
      · exact ⟨-10, 13, -10, by norm_num⟩
      · exact ⟨-10, 31, -30, by norm_num⟩
      · exact ⟨358, 462, -524, by norm_num⟩
      · exact ⟨-265, 2162, -2160, by norm_num⟩
      · exact ⟨105, 134, -152, by norm_num⟩
      · exact ⟨-138, 285, -273, by norm_num⟩
      · exact ⟨105, 206, -214, by norm_num⟩
      · exact ⟨383, 535, -593, by norm_num⟩
      · exact ⟨108, 394, -396, by norm_num⟩
      · exact ⟨-42, 89, -85, by norm_num⟩
      · exact ⟨232, 566, -578, by norm_num⟩
      · exact ⟨120, 315, -320, by norm_num⟩
      · exact ⟨140, 302, -311, by norm_num⟩
      · exact ⟨177, 255, -280, by norm_num⟩
      · exact ⟨-232, 371, -337, by norm_num⟩
      · exact ⟨-283, 395, -338, by norm_num⟩
      · exact ⟨161, 355, -365, by norm_num⟩
      · exact ⟨120, 124, -153, by norm_num⟩
      · exact ⟨174, 338, -352, by norm_num⟩
      · exact ⟨274, 551, -572, by norm_num⟩
      · exact ⟨121, 135, -161, by norm_num⟩
      · exact ⟨74, 167, -171, by norm_num⟩
      · exact ⟨253, 476, -498, by norm_num⟩
      · exact ⟨-39, 60, -53, by norm_num⟩
      · exact ⟨23, 48, -49, by norm_num⟩
      · exact ⟨31, 35, -41, by norm_num⟩
      · exact ⟨-32, 184, -183, by norm_num⟩
      · exact ⟨413, 527, -600, by norm_num⟩
      · exact ⟨-179, 516, -508, by norm_num⟩
      · exact ⟨-151, 191, -151, by norm_num⟩
      · exact ⟨281, 336, -391, by norm_num⟩
      · exact ⟨-145, 441, -435, by norm_num⟩
      · exact ⟨-60, 469, -468, by norm_num⟩
      · exact ⟨-27, 143, -142, by norm_num⟩
      · exact ⟨277, 332, -386, by norm_num⟩
      · exact ⟨-101, 511, -509, by norm_num⟩
      · exact ⟨5, 10, -10, by norm_num⟩
      · exact ⟨72, 123, -130, by norm_num⟩
      · exact ⟨-6, 13, -12, by norm_num⟩
      · exact ⟨268, 371, -412, by norm_num⟩
      · exact ⟨-235, 484, -464, by norm_num⟩
      · exact ⟨-17, 72, -71, by norm_num⟩
      · exact ⟨110, 198, -208, by norm_num⟩
      · exact ⟨-57, 218, -216, by norm_num⟩
      · exact ⟨-91, 278, -274, by norm_num⟩
      · exact ⟨153, 455, -460, by norm_num⟩
      · exact ⟨-83, 289, -286, by norm_num⟩
      · exact ⟨-39, 247, -246, by norm_num⟩
      · exact ⟨59, 134, -137, by norm_num⟩
      · exact ⟨62, 63, -78, by norm_num⟩
      · exact ⟨181, 540, -546, by norm_num⟩
      · exact ⟨-196, 427, -412, by norm_num⟩
      · exact ⟨-55, 412, -411, by norm_num⟩
      · exact ⟨-65, 265, -263, by norm_num⟩
      · exact ⟨-127, 401, -396, by norm_num⟩
      · exact ⟨347, 510, -558, by norm_num⟩
      · exact ⟨-83, 178, -171, by norm_num⟩
      · exact ⟨92, 392, -393, by norm_num⟩
      · exact ⟨-6, 8, -6, by norm_num⟩
      · exact ⟨-86, 175, -167, by norm_num⟩
      · exact ⟨350, 425, -492, by norm_num⟩
      · exact ⟨-52, 379, -378, by norm_num⟩
      · exact ⟨-299, 567, -537, by norm_num⟩
      · exact ⟨-462, 599, -487, by norm_num⟩
      · exact ⟨78, 484, -484, by norm_num⟩
      · exact ⟨-14, 19, -15, by norm_num⟩
      · exact ⟨-23, 113, -112, by norm_num⟩
      · exact ⟨107, 126, -147, by norm_num⟩
      · exact ⟨128, 509, -511, by norm_num⟩
      · exact ⟨-133, 282, -271, by norm_num⟩
      · exact ⟨-214, 486, -471, by norm_num⟩
      · exact ⟨-65, 135, -129, by norm_num⟩
      · exact ⟨-252, 512, -490, by norm_num⟩
      · exact ⟨-77, 173, -167, by norm_num⟩
      · exact ⟨127, 379, -383, by norm_num⟩
      · exact ⟨-19, 26, -21, by norm_num⟩
      · exact ⟨54, 278, -278, by norm_num⟩
      · exact ⟨72, 429, -429, by norm_num⟩
      · exact ⟨-3, 5, -4, by norm_num⟩
      · exact ⟨-126, 224, -209, by norm_num⟩
      · exact ⟨-309, 499, -455, by norm_num⟩
      · exact ⟨-241, 382, -346, by norm_num⟩
      · exact ⟨-333, 428, -345, by norm_num⟩
      · exact ⟨-58, 446, -445, by norm_num⟩
      · exact ⟨129, 515, -517, by norm_num⟩
      · exact ⟨39, 170, -170, by norm_num⟩
      · exact ⟨-99, 496, -494, by norm_num⟩
      · exact ⟨-173, 245, -211, by norm_num⟩
      · exact ⟨-67, 553, -552, by norm_num⟩
      · exact ⟨-288, 394, -333, by norm_num⟩
      · exact ⟨-89, 269, -265, by norm_num⟩
      · exact ⟨-4, 10, -9, by norm_num⟩
      · exact ⟨-49, 347, -346, by norm_num⟩
      · exact ⟨-1, 3, -1, by norm_num⟩
      · exact ⟨-64, 259, -257, by norm_num⟩
      · exact ⟨259, 301, -354, by norm_num⟩
      · exact ⟨-54, 401, -400, by norm_num⟩
      · exact ⟨217, 443, -459, by norm_num⟩
      · exact ⟨-53, 390, -389, by norm_num⟩
      · exact ⟨106, 209, -217, by norm_num⟩
      · exact ⟨70, 127, -133, by norm_num⟩
      · exact ⟨-33, 193, -192, by norm_num⟩
      · exact ⟨-13, 20, -17, by norm_num⟩
      · exact ⟨-86, 123, -106, by norm_num⟩
      · exact ⟨-168, 549, -543, by norm_num⟩
      · exact ⟨-73, 315, -313, by norm_num⟩
      · exact ⟨43, 197, -197, by norm_num⟩
      · exact ⟨27, 61, -62, by norm_num⟩
      · exact ⟨49, 119, -121, by norm_num⟩
      · exact ⟨176, 219, -251, by norm_num⟩
      · exact ⟨-117, 355, -350, by norm_num⟩
      · exact ⟨5, 5, -5, by norm_num⟩
      · exact ⟨-107, 557, -555, by norm_num⟩
      · exact ⟨235, 381, -408, by norm_num⟩
      · exact ⟨-136, 444, -439, by norm_num⟩
      · exact ⟨45, 211, -211, by norm_num⟩
      · exact ⟨-191, 297, -267, by norm_num⟩
      · exact ⟨299, 497, -530, by norm_num⟩
      · exact ⟨82, 221, -224, by norm_num⟩
      · exact ⟨-96, 301, -297, by norm_num⟩
      · exact ⟨4, 5, -4, by norm_num⟩
      · exact ⟨71, 420, -420, by norm_num⟩
      · exact ⟨-158, 216, -182, by norm_num⟩
      · exact ⟨-73, 160, -154, by norm_num⟩
      · exact ⟨-155, 338, -326, by norm_num⟩
      · exact ⟨227, 242, -295, by norm_num⟩
      · exact ⟨242, 493, -511, by norm_num⟩
      · exact ⟨47, 142, -143, by norm_num⟩
      · exact ⟨-111, 273, -266, by norm_num⟩
      · exact ⟨-113, 233, -223, by norm_num⟩
      · exact ⟨-315, 548, -510, by norm_num⟩
      · exact ⟨-38, 238, -237, by norm_num⟩
      · exact ⟨97, 335, -337, by norm_num⟩
      · exact ⟨-286, 549, -521, by norm_num⟩
      · exact ⟨-197, 595, -587, by norm_num⟩
      · exact ⟨-145, 284, -270, by norm_num⟩
      · exact ⟨125, 370, -374, by norm_num⟩
      · exact ⟨-178, 398, -385, by norm_num⟩
      · exact ⟨-171, 518, -511, by norm_num⟩
      · exact ⟨179, 531, -537, by norm_num⟩
      · exact ⟨-114, 249, -240, by norm_num⟩
      · exact ⟨8, 13, -13, by norm_num⟩
      · exact ⟨4, 5, -3, by norm_num⟩
      · exact ⟨179, 353, -367, by norm_num⟩
      · exact ⟨-16, 21, -16, by norm_num⟩
      · exact ⟨-128, 551, -548, by norm_num⟩
      · exact ⟨-24, 121, -120, by norm_num⟩
      · exact ⟨127, 503, -505, by norm_num⟩
      · exact ⟨42, 190, -190, by norm_num⟩
      · exact ⟨172, 543, -548, by norm_num⟩
      · exact ⟨106, 383, -385, by norm_num⟩
      · exact ⟨74, 447, -447, by norm_num⟩
      · exact ⟨-213, 295, -251, by norm_num⟩
      · exact ⟨-25, 65, -63, by norm_num⟩
      · exact ⟨221, 429, -447, by norm_num⟩
      · exact ⟨4, 10, -9, by norm_num⟩
      · exact ⟨62, 69, -82, by norm_num⟩
      · exact ⟨-212, 335, -303, by norm_num⟩
      · exact ⟨367, 495, -554, by norm_num⟩
      · exact ⟨-67, 115, -106, by norm_num⟩
      · exact ⟨184, 435, -445, by norm_num⟩
      · exact ⟨3, 12, -11, by norm_num⟩
      · exact ⟨-25, 38, -33, by norm_num⟩
      · exact ⟨-43, 286, -285, by norm_num⟩
      · exact ⟨-192, 445, -432, by norm_num⟩
      · exact ⟨134, 411, -415, by norm_num⟩
      · exact ⟨-279, 390, -334, by norm_num⟩
      · exact ⟨-395, 598, -533, by norm_num⟩
      · exact ⟨-244, 312, -250, by norm_num⟩
      · exact ⟨101, 303, -306, by norm_num⟩
      · exact ⟨278, 350, -400, by norm_num⟩
      · exact ⟨-250, 335, -279, by norm_num⟩
      · exact ⟨46, 218, -218, by norm_num⟩
      · exact ⟨54, 103, -107, by norm_num⟩
      · exact ⟨254, 266, -327, by norm_num⟩
      · exact ⟨-61, 481, -480, by norm_num⟩
      · exact ⟨-45, 306, -305, by norm_num⟩
      · exact ⟨-15, 62, -61, by norm_num⟩
      · exact ⟨-345, 462, -385, by norm_num⟩
      · exact ⟨-270, 348, -281, by norm_num⟩
      · exact ⟨-55, 72, -58, by norm_num⟩
      · exact ⟨-37, 229, -228, by norm_num⟩
      · exact ⟨-368, 480, -392, by norm_num⟩
      · exact ⟨-186, 383, -367, by norm_num⟩
      · exact ⟨-71, 125, -116, by norm_num⟩
      · exact ⟨90, 108, -125, by norm_num⟩
      · exact ⟨-174, 440, -430, by norm_num⟩
      · exact ⟨119, 456, -458, by norm_num⟩
      · exact ⟨-16, 68, -67, by norm_num⟩
      · exact ⟨-104, 248, -241, by norm_num⟩
      · exact ⟨110, 405, -407, by norm_num⟩
      · exact ⟨-35, 211, -210, by norm_num⟩
      · exact ⟨-1, 7, -4, by norm_num⟩
      · exact ⟨63, 148, -151, by norm_num⟩
      · exact ⟨-75, 328, -326, by norm_num⟩
      · exact ⟨102, 197, -205, by norm_num⟩
      · exact ⟨192, 243, -277, by norm_num⟩
      · exact ⟨345, 423, -488, by norm_num⟩
      · exact ⟨130, 521, -523, by norm_num⟩
      · exact ⟨-212, 350, -321, by norm_num⟩
      · exact ⟨-287, 526, -495, by norm_num⟩
      · exact ⟨-184, 366, -349, by norm_num⟩
      · exact ⟨-214, 598, -588, by norm_num⟩
      · exact ⟨-45, 117, -114, by norm_num⟩
      · exact ⟨-69, 578, -577, by norm_num⟩
      · exact ⟨91, 190, -196, by norm_num⟩
      · exact ⟨192, 393, -407, by norm_num⟩
      · exact ⟨11, 22, -22, by norm_num⟩
      · exact ⟨-47, 164, -162, by norm_num⟩
      · exact ⟨292, 567, -591, by norm_num⟩
      · exact ⟨-32, 185, -184, by norm_num⟩
      · exact ⟨132, 454, -457, by norm_num⟩
      · exact ⟨-303, 441, -386, by norm_num⟩
      · exact ⟨-6, 23, -22, by norm_num⟩
      · exact ⟨186, 524, -531, by norm_num⟩
      · exact ⟨70, 411, -411, by norm_num⟩
      · exact ⟨-100, 186, -175, by norm_num⟩
      · exact ⟨117, 563, -564, by norm_num⟩
      · exact ⟨-167, 228, -192, by norm_num⟩
      · exact ⟨252, 497, -517, by norm_num⟩
      · exact ⟨-134, 590, -587, by norm_num⟩
      · exact ⟨-11, 42, -41, by norm_num⟩
      · exact ⟨-244, 324, -268, by norm_num⟩
      · exact ⟨-205, 417, -399, by norm_num⟩
      · exact ⟨2, 17, -16, by norm_num⟩
      · exact ⟨131, 170, -192, by norm_num⟩
      · exact ⟨-130, 375, -369, by norm_num⟩
      · exact ⟨5, 14, -13, by norm_num⟩
      · exact ⟨38, 68, -71, by norm_num⟩
      · exact ⟨84, 541, -541, by norm_num⟩
      · exact ⟨-66, 541, -540, by norm_num⟩
      · exact ⟨38, 163, -163, by norm_num⟩
      · exact ⟨109, 340, -343, by norm_num⟩
      · exact ⟨-44, 67, -59, by norm_num⟩
      · exact ⟨318, 434, -484, by norm_num⟩
      · exact ⟨211, 490, -502, by norm_num⟩
      · exact ⟨-131, 237, -222, by norm_num⟩
      · exact ⟨192, 443, -454, by norm_num⟩
      · exact ⟨-178, 265, -234, by norm_num⟩
      · exact ⟨-50, 358, -357, by norm_num⟩
      · exact ⟨86, 354, -355, by norm_num⟩
      · exact ⟨-196, 273, -233, by norm_num⟩
      · exact ⟨-158, 322, -308, by norm_num⟩
      · exact ⟨-34, 47, -39, by norm_num⟩
      · exact ⟨112, 144, -163, by norm_num⟩
      · exact ⟨172, 211, -243, by norm_num⟩
      · exact ⟨4, 17, -16, by norm_num⟩
      · exact ⟨10, 17, -17, by norm_num⟩
      · exact ⟨-314, 397, -315, by norm_num⟩
      · exact ⟨698, 1715, -1752, by norm_num⟩
      · exact ⟨-235, 600, -587, by norm_num⟩
      · exact ⟨-47, 64, -53, by norm_num⟩
      · exact ⟨355, 443, -508, by norm_num⟩
      · exact ⟨253, 419, -447, by norm_num⟩
      · exact ⟨-259, 533, -511, by norm_num⟩
      · exact ⟨210, 230, -277, by norm_num⟩
      · exact ⟨-57, 123, -118, by norm_num⟩

end OMA.R_oeis_a336205_R1
