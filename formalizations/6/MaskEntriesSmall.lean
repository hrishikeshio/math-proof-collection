import MaskCertificate

/-! Positive binary-mask certificates for the original coefficient table.
Each packed natural lists ascending identifiers, low-order digit first.
The Lean kernel checks every visited orbit using chunk_sound. -/

namespace CyclicEndpoints.Fold.Certificate

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem check_0_0 : count 0 0+1 ≤ count 0 1 :=
  chunk_sound (data:=0) (by rfl)

theorem coefficient_0 : 1 ≤ h 1 :=
  final_bound (t:=0) (hi:=1) check_0_0


private theorem check_1_0 : count 1 0+1 ≤ count 1 1 :=
  chunk_sound (data:=0) (by rfl)

theorem coefficient_1 : 1 ≤ h 2 :=
  final_bound (t:=1) (hi:=1) check_1_0


private theorem check_2_0 : count 2 0+4 ≤ count 2 10 :=
  chunk_sound (data:=37920) (by rfl)

theorem coefficient_2 : 4 ≤ h 3 :=
  final_bound (t:=2) (hi:=10) check_2_0


private theorem check_3_0 : count 3 0+7 ≤ count 3 50 :=
  chunk_sound (data:=3405393215616) (by rfl)

theorem coefficient_3 : 7 ≤ h 4 :=
  final_bound (t:=3) (hi:=50) check_3_0


private theorem check_4_0 : count 4 0+22 ≤ count 4 196 :=
  chunk_sound (data:=73200231630774717121875672158064070045274261642543616) (by rfl)

theorem coefficient_4 : 22 ≤ h 5 :=
  final_bound (t:=4) (hi:=196) check_4_0


private theorem check_5_0 : count 5 0+40 ≤ count 5 774 :=
  chunk_sound (data:=1951199053338433070595899615739021711544210770931047108317638411807716416030053560910316108747030910856291329173975205888) (by rfl)

private theorem check_5_1 : count 5 774+1 ≤ count 5 838 :=
  chunk_sound (data:=837) (by rfl)

theorem coefficient_5 : 41 ≤ h 6 :=
  final_bound (t:=5) (hi:=838) (append_bounds check_5_0 check_5_1)


private theorem check_6_0 : count 6 0+40 ≤ count 6 514 :=
  chunk_sound (data:=391076000812175865035832779744761273602432436268237627016777694508817773230603550938082687269244605067598017984458417910206422655177548084813824) (by rfl)

private theorem check_6_1 : count 6 514+40 ≤ count 6 2185 :=
  chunk_sound (data:=1664932001637731245101388280284096212023106703712930853529710920126766172733532542547453631536578627075017914787481496859647383206688703868060162) (by rfl)

private theorem check_6_2 : count 6 2185+33 ≤ count 6 3588 :=
  chunk_sound (data:=141368336089566461131524158827554935396499424399308426759352602999458444924524441198914551407979524308212839168701192336) (by rfl)

theorem coefficient_6 : 113 ≤ h 7 :=
  final_bound (t:=6) (hi:=3588) (append_bounds (append_bounds check_6_0 check_6_1) check_6_2)


end CyclicEndpoints.Fold.Certificate
