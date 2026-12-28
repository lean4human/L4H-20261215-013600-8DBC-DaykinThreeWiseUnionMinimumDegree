import Helpers.BillSound
import Helpers.ScoreCeiling
import Helpers.Sharp

/- Two chains bound the number of simultaneous kernel reductions in the proof sandbox. -/

namespace Six
theorem c0_0 : sub0 0 = 0 := by decide +kernel
theorem c0_1 : sub1 0 = 0 := by decide +kernel
theorem c0_2 : sub2 0 = 0 := by decide +kernel
theorem c0_3 : sub3 0 = 0 := by decide +kernel
theorem c0_4 : sub4 0 = 0 := by decide +kernel
theorem c0_5 : sub5 0 = 0 := by decide +kernel
theorem c0_6 : sub6 0 = 0 := by decide +kernel
theorem c0_7 : sub7 0 = 0 := by decide +kernel
theorem c1_0 : sub0 1 = -18677434220105095442426409474191836774679210145965568000 := by decide +kernel
theorem c1_1 : sub1 1 = 10530490715408500374015019324899137944488632319733708800 := by decide +kernel
theorem c1_2 : sub2 1 = -7163034139406040454680975788348098893643030937574604800 := by decide +kernel
theorem c1_3 : sub3 1 = 18875612125555242035855427553210845007108015881362073600 := by decide +kernel
theorem c1_4 : sub4 1 = -6159752104884982949665797131724276180750134803523020800 := by decide +kernel
theorem c1_5 : sub5 1 = -7163034139406040454680975788348098893643030937574604800 := by decide +kernel
theorem c1_6 : sub6 1 = 14703051420481871204935223439054991475798324100547891200 := by decide +kernel
theorem c1_7 : sub7 1 = -11335594844479411285601179902503952424952722718388787200 := by decide +kernel
theorem c2_0 : sub0 2 = -45149035673168836981156809066417654347107510398081868800 := by decide +kernel
theorem c2_1 : sub1 2 = 30079673066681040912060517222079971209636864485448652800 := by decide +kernel
theorem c2_2 : sub2 2 = 13467380844338345118510659224846969596870190999817702400 := by decide +kernel
theorem c2_3 : sub3 2 = 16001277636555436226181057084027449867663669700933734400 := by decide +kernel
theorem c2_4 : sub4 2 = -17319382356679468631588048360567966730256094013454848000 := by decide +kernel
theorem c2_5 : sub5 2 = 8078519563112792107972256009317794323641504096797542400 := by decide +kernel
theorem c2_6 : sub6 2 = -3697050897633642722733231757247347864056247487321932800 := by decide +kernel
theorem c2_7 : sub7 2 = -7830211425927991413973985708316636678687806464304563200 := by decide +kernel
theorem row0 : Good 0 := batchProof 0 c0_0 c0_1 c0_2 c0_3 c0_4 c0_5 c0_6 c0_7 (by decide +kernel)
theorem row1 : Good 1 := batchProof 1 c1_0 c1_1 c1_2 c1_3 c1_4 c1_5 c1_6 c1_7 (by decide +kernel)
theorem row2 : Good 2 := batchProof 2 c2_0 c2_1 c2_2 c2_3 c2_4 c2_5 c2_6 c2_7 (by decide +kernel)
end Six
