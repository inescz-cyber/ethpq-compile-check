import Mathlib.Algebra.Order.BigOperators.Group.Finset

-- GoalBundleChernoff9999B512: 99.99% Chernoff budgets for SLH-DSA bundles at batch b = 512.
--
-- pr-469 (GoalBundleChernoff9999) formalized the ai = 10,000 instances dropped
-- from pr-422, at b = 1024 for all six FIPS 205 sets. Its limitations state:
-- "Instances are proved at b = 1024 for the six FIPS 205 sets at ai = 10,000
-- (99.99% level) only; other batch sizes and confidence levels are covered
-- only by pr-422's generic theorems, whose side inequality must be
-- re-discharged per instance."
-- This record re-discharges that side inequality at the other batch size
-- b = 512, same ai = 10,000, all six sets, reusing pr-422's Chernoff law
-- (its `result` mean anchor and `bi'` budget criterion) as a dependency.
-- Budgets: 128s 3,857,520; 128f 8,042,560; 192s 8,000,976; 192f 16,768,800; 256s 14,515,296; 256f 23,695,200. Each is below its b = 512 worst case.
-- Tilt parameters were found by exact-arithmetic search over pr-422's UU
-- recursion and the bi' side inequality (replicated in Python, all six
-- instances verified with exact big integers before formalization); they
-- are not claimed optimal. Compact certificate: this source is about
-- 3.5 KB, far under the 65,536-byte evidence cap that forced pr-422 to
-- drop its 99.99% instances.
namespace Contribution
open Finset Nat
open _root_.B_e86c63eb7a4e64d536c077ca9a32816f9817e161db2d789dbbc0f94222ee2f98.Contribution
open _root_.B_5beabb9e5926bc8451f228ab4aae5a269325a6dca35ed22485017d41c8a8a2b5.Contribution
open _root_.B_cc79e1f744a89a0555868c192fb092b3681771ee742ccc3283b83d18b2a11e10.Contribution

-- Instance code packing (n, c, L, d, t, h, b, A, ai) into one numeral, as pr-422/pr-469.
def code512(n c L d t h b A ai:Nat):Nat := P (M (P (M (P (M (P (M (P (M (P (M (P (M (P (M n 1000) c) 100) L) 100) d) 100) t) 100) h) 10000) b) 100000000) A) 100000) ai
def TB1_512 := [161833507096305120385752010000, 162323522036605120804256010000, 242565107096305120800097610000]
def TB2_512 := [242985122036605121676880010000, 323316708086405121451529610000, 323516717046805122369520010000]
def TB512 := TB1_512 ++ TB2_512
notation:1024 "EX512 " e:1024 => ∃n c L d t h b A ai, ai*CA n c L d t h b A ≤ NB h b ∧ e = code512 n c L d t h b A ai
def GoalBundleChernoff9999B512 := (∀n c L d t h b, d*t=h → (∑f:F h b, Fs n c L d t h b f) = S1t n c L d t h b) ∧ (∀e, e ∈ TB512 → EX512 e)
notation:1024 "B8 " n:1024 c:1024 L:1024 d:1024 t:1024 h:1024 p:1024 sn:1024 S:1024 R0:1024 => fun T A ai m R1 s2 => bi' n c L d t h 512 p 10000 sn 1024 T A ai S R0 m R1 s2

set_option maxRecDepth 1000000
set_option exponentiation.threshold 4096

-- Budget instances, first half: 128s, 128f, 192s at 99.99% (b = 512).
lemma r1_512 : ∀ e ∈ TB1_512, EX512 e := by
  h b1 := B8 16 183 35 7 9 63 10200 2260 1000 398264651
  h b3 := B8 16 232 35 22 3 66 10150 10 2000 8552330950416
  h b4 := B8 24 256 51 7 9 63 10140 2770 1000 1091327
  intro e he
  simp [TB1_512] at he
  obtain rfl | rfl | rfl := he
  · e E7 b1 147397 3857520 10000 147 2595 397 D
  · e E7 b3 383874 8042560 10000 191 1310277173111 1874 D
  · e E7 b4 202300 8000976 10000 202 64 300 D

-- Budget instances, second half: 192f, 256s, 256f at 99.99% (b = 512).
lemma r2_512 : ∀ e ∈ TB2_512, EX512 e := by
  h b6 := B8 24 298 51 22 3 66 10091 43 2000 73860517
  h b7 := B8 32 331 67 8 8 64 10188 28 1000 122725918
  h b8 := B8 32 351 67 17 4 68 10083 80 2000 15119393
  intro e he
  simp [TB2_512] at he
  obtain rfl | rfl | rfl := he
  · e E7 b6 546122 16768800 10000 273 3 122 D
  · e E7 b7 284129 14515296 10000 284 11 129 D
  · e E7 b8 560761 23695200 10000 280 539 761 D

-- Assembly: pr-422 mean anchor + the six b = 512, ai = 10,000 budget instances.
lemma result : GoalBundleChernoff9999B512 := by
  e ⟨_root_.B_e86c63eb7a4e64d536c077ca9a32816f9817e161db2d789dbbc0f94222ee2f98.Contribution.result.1, fun e he => (List.mem_append.mp he).elim (r1_512 e) (r2_512 e)⟩
end Contribution

#print axioms Contribution.result
