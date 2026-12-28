import Helpers.Slices6
namespace Six

theorem fastPop_0 : fastPop (reprB 0) = 0 := by decide +kernel
theorem pop_0 : pop (reprB 0) = 0 := (fastPop_eq _).symm.trans fastPop_0
theorem inHalf_0 : inHalf (reprB 0) = true := by decide +kernel

theorem fastPop_10 : fastPop (reprB 10) = 8 := by decide +kernel
theorem pop_10 : pop (reprB 10) = 8 := (fastPop_eq _).symm.trans fastPop_10
theorem inHalf_10 : inHalf (reprB 10) = true := by decide +kernel

theorem fastPop_38 : fastPop (reprB 38) = 16 := by decide +kernel
theorem pop_38 : pop (reprB 38) = 16 := (fastPop_eq _).symm.trans fastPop_38
theorem inHalf_38 : inHalf (reprB 38) = true := by decide +kernel

theorem fastPop_527 : fastPop (reprB 527) = 20 := by decide +kernel
theorem pop_527 : pop (reprB 527) = 20 := (fastPop_eq _).symm.trans fastPop_527
theorem inHalf_527 : inHalf (reprB 527) = false := by decide +kernel

theorem fastPop_533 : fastPop (reprB 533) = 24 := by decide +kernel
theorem pop_533 : pop (reprB 533) = 24 := (fastPop_eq _).symm.trans fastPop_533
theorem inHalf_533 : inHalf (reprB 533) = true := by decide +kernel

theorem fastPop_538 : fastPop (reprB 538) = 32 := by decide +kernel
theorem pop_538 : pop (reprB 538) = 32 := (fastPop_eq _).symm.trans fastPop_538
theorem inHalf_538 : inHalf (reprB 538) = true := by decide +kernel

end Six
