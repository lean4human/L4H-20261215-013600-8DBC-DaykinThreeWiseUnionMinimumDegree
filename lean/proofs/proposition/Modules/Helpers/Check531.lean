import Helpers.Check531B

namespace Six
theorem c537_0 : sub0 537 = 121788578876529112899349856741263662099910606437580800 := by decide +kernel
theorem c537_1 : sub1 537 = -999704742626956588981386866924414554454175825599692800 := by decide +kernel
theorem c537_2 : sub2 537 = -225449191217265397837223343073678706211207594208051200 := by decide +kernel
theorem c537_3 : sub3 537 = -1148932307867817660799718631108254139737131295829196800 := by decide +kernel
theorem c537_4 : sub4 537 = -27438986364331958918981907442575923183044863791923200 := by decide +kernel
theorem c537_5 : sub5 537 = -881474548996125319734162555514162883046744925283942400 := by decide +kernel
theorem c537_6 : sub6 537 = -325894116846054102555645435810255093748955804250931200 := by decide +kernel
theorem c537_7 : sub7 537 = -871142091792782052210460071256300245088236735312691200 := by decide +kernel
theorem c538_0 : sub0 538 = 0 := by decide +kernel
theorem c538_1 : sub1 538 = 0 := by decide +kernel
theorem c538_2 : sub2 538 = 0 := by decide +kernel
theorem c538_3 : sub3 538 = 0 := by decide +kernel
theorem c538_4 : sub4 538 = 0 := by decide +kernel
theorem c538_5 : sub5 538 = 0 := by decide +kernel
theorem c538_6 : sub6 538 = 0 := by decide +kernel
theorem c538_7 : sub7 538 = 0 := by decide +kernel
theorem row537 : Good 537 := batchProof 537 c537_0 c537_1 c537_2 c537_3 c537_4 c537_5 c537_6 c537_7 (by decide +kernel)
theorem row538 : Good 538 := batchProof 538 c538_0 c538_1 c538_2 c538_3 c538_4 c538_5 c538_6 c538_7 (by decide +kernel)
theorem rows531 : AllGood [531, 532, 533, 534, 535, 536, 537, 538] :=
  allCons row531 (allCons row532 (allCons row533 (allCons row534 (allCons row535 (allCons row536 (allCons row537 (allCons row538 (allNil))))))))
end Six
