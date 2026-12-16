import Cover
namespace AGlob.Entry
open Plan
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 8192

def d3_0 : Plan := fork .t (fork .beta (fork .s keep keep) (fork .s keep keep)) (fork .beta (fork .s keep drop) (fork .s keep drop))
def d3_1 : Plan := fork .t (fork .beta (fork .s keep (fork .t keep keep)) (fork .s keep (fork .t keep keep))) drop
def d3_2 : Plan := fork .t (fork .beta (fork .s keep keep) (fork .s (fork .t keep keep) (fork .t keep keep))) (fork .beta (fork .s keep drop) (fork .s (fork .t keep drop) drop))
def d3_3 : Plan := fork .beta (fork .s (fork .t keep keep) (fork .t keep keep)) (fork .s (fork .t keep keep) (fork .t keep keep))
def d3_4 : Plan := fork .beta (fork .s (fork .t keep drop) (fork .t keep drop)) (fork .s (fork .t keep drop) (fork .t keep drop))
def d3_5 : Plan := fork .beta (fork .s (fork .t keep keep) (fork .t keep keep)) (fork .s (fork .t keep keep) (fork .t keep drop))
def d3_6 : Plan := fork .beta (fork .s (fork .t d3_3 drop) (fork .t d3_4 drop)) (fork .s (fork .t d3_5 drop) (fork .t d3_4 drop))
def d3_7 : Plan := fork .beta (fork .s (fork .t d3_4 drop) (fork .t (fork .beta drop drop) drop)) (fork .s (fork .t d3_4 drop) (fork .t drop drop))
def d3_8 : Plan := fork .s (fork .s (fork .beta (fork .s d3_0 d3_1) (fork .s d3_2 (fork .t d3_3 drop))) d3_6) (fork .s d3_7 drop)
def low0 : Plan := d3_8
theorem low0_ok : check .low low0 (root .low 0) = true := by decide +kernel
theorem low0_count : numDrop low0 = 36 ∧ numKeep low0 = 59 := by decide +kernel
def d3_9 : Plan := fork .beta (fork .s keep (fork .t keep keep)) (fork .s (fork .t keep keep) (fork .t keep keep))
def d3_10 : Plan := fork .t d3_9 (fork .beta (fork .s (fork .t keep drop) drop) (fork .s (fork .t keep drop) drop))
def d3_11 : Plan := fork .beta (fork .s (fork .t d3_3 drop) (fork .t d3_4 drop)) (fork .s (fork .t d3_3 drop) (fork .t d3_4 drop))
def d3_12 : Plan := fork .s (fork .beta (fork .s d3_0 (fork .t d3_3 drop)) (fork .s d3_10 (fork .t d3_3 drop))) d3_11
def d3_13 : Plan := fork .beta (fork .s (fork .t d3_4 drop) (fork .t (fork .beta drop drop) drop)) (fork .s (fork .t d3_4 drop) (fork .t (fork .beta drop drop) drop))
def low1 : Plan := (fork .s d3_12 (fork .s d3_13 drop))
theorem low1_ok : check .low low1 (root .low 1) = true := by decide +kernel
theorem low1_count : numDrop low1 = 37 ∧ numKeep low1 = 63 := by decide +kernel
def d3_14 : Plan := fork .beta (fork .s keep (fork .t keep drop)) (fork .s (fork .t keep drop) (fork .t drop drop))
def d3_15 : Plan := fork .beta (fork .s (fork .t keep drop) (fork .t drop drop)) (fork .s (fork .t keep drop) drop)
def d3_16 : Plan := fork .beta (fork .s (fork .t d3_9 d3_14) (fork .t d3_3 drop)) (fork .s (fork .t d3_3 d3_15) (fork .t d3_3 drop))
def d3_17 : Plan := fork .beta (fork .s (fork .t keep drop) (fork .t keep drop)) (fork .s (fork .t keep drop) (fork .t (fork .beta keep keep) drop))
def d3_18 : Plan := fork .beta (fork .s (fork .t d3_4 drop) (fork .t (fork .beta (fork .s drop drop) drop) drop)) (fork .s (fork .t d3_17 drop) (fork .t (fork .beta drop drop) drop))
def low2 : Plan := (fork .s (fork .s d3_16 d3_11) (fork .s d3_18 (fork .beta drop drop)))
theorem low2_ok : check .low low2 (root .low 2) = true := by decide +kernel
theorem low2_count : numDrop low2 = 42 ∧ numKeep low2 = 69 := by decide +kernel
def d3_19 : Plan := fork .beta (fork .s (fork .t keep drop) (fork .t keep drop)) (fork .s (fork .t keep drop) (fork .t drop drop))
def d3_20 : Plan := fork .beta (fork .s (fork .t d3_3 d3_4) (fork .t d3_3 drop)) (fork .s (fork .t d3_3 d3_19) (fork .t d3_3 drop))
def d3_21 : Plan := fork .beta (fork .s (fork .t keep drop) (fork .t keep drop)) (fork .s (fork .t (fork .beta keep keep) drop) (fork .t (fork .beta keep keep) drop))
def d3_22 : Plan := fork .beta (fork .s (fork .t d3_3 drop) (fork .t d3_4 drop)) (fork .s (fork .t d3_3 drop) (fork .t d3_21 drop))
def d3_23 : Plan := fork .s (fork .t d3_4 drop) (fork .t (fork .beta (fork .s (fork .t drop drop) drop) drop) drop)
def d3_24 : Plan := fork .beta (fork .s (fork .t (fork .beta keep keep) drop) (fork .t (fork .beta keep keep) drop)) (fork .s (fork .t (fork .beta keep keep) drop) (fork .t (fork .beta keep keep) drop))
def d3_25 : Plan := fork .s (fork .beta d3_23 (fork .s (fork .t d3_24 drop) (fork .t (fork .beta drop drop) drop))) (fork .beta drop drop)
def low3 : Plan := (fork .s (fork .s d3_20 d3_22) d3_25)
theorem low3_ok : check .low low3 (root .low 3) = true := by decide +kernel
theorem low3_count : numDrop low3 = 43 ∧ numKeep low3 = 77 := by decide +kernel
def d3_26 : Plan := fork .beta (fork .s (fork .t d3_3 d3_4) (fork .t d3_3 (fork .beta drop drop))) (fork .s (fork .t d3_3 d3_4) (fork .t d3_3 drop))
def d3_27 : Plan := fork .beta (fork .s (fork .t keep drop) (fork .t (fork .beta keep keep) drop)) (fork .s (fork .t (fork .beta keep keep) drop) (fork .t (fork .beta keep keep) drop))
def d3_28 : Plan := fork .s (fork .t (fork .beta keep keep) keep) (fork .t (fork .beta keep keep) (fork .beta keep keep))
def d3_29 : Plan := fork .s (fork .t (fork .beta keep keep) (fork .beta keep keep)) (fork .t (fork .beta keep keep) (fork .beta keep keep))
def d3_30 : Plan := fork .beta (fork .s (fork .t d3_3 drop) (fork .t d3_27 drop)) (fork .s (fork .t (fork .beta d3_28 d3_29) drop) (fork .t d3_24 drop))
def d3_31 : Plan := fork .t (fork .beta (fork .s (fork .t (fork .beta drop drop) drop) drop) (fork .s drop drop)) drop
def d3_32 : Plan := fork .s (fork .t (fork .beta keep keep) drop) (fork .t (fork .beta keep (fork .s keep drop)) drop)
def d3_33 : Plan := fork .beta (fork .s (fork .t (fork .beta keep keep) drop) (fork .t (fork .beta keep keep) drop)) d3_32
def d3_34 : Plan := fork .beta (fork .s (fork .t d3_24 drop) d3_31) (fork .s (fork .t d3_33 drop) (fork .t (fork .beta drop drop) drop))
def low4 : Plan := (fork .s (fork .s d3_26 d3_30) (fork .s d3_34 (fork .beta drop drop)))
theorem low4_ok : check .low low4 (root .low 4) = true := by decide +kernel
theorem low4_count : numDrop low4 = 46 ∧ numKeep low4 = 94 := by decide +kernel
def d3_35 : Plan := fork .beta (fork .s (fork .t keep keep) (fork .t keep keep)) (fork .s (fork .t keep keep) (fork .t (fork .beta keep keep) (fork .beta keep keep)))
def d3_36 : Plan := fork .s (fork .t d3_35 d3_4) (fork .t (fork .beta d3_29 d3_29) (fork .beta (fork .s drop drop) drop))
def d3_37 : Plan := fork .beta (fork .s (fork .t keep keep) (fork .t (fork .beta keep keep) (fork .beta keep keep))) d3_29
def d3_38 : Plan := fork .beta d3_36 (fork .s (fork .t d3_37 d3_27) (fork .t (fork .beta d3_29 d3_29) (fork .beta drop drop)))
def d3_39 : Plan := fork .s (fork .t (fork .beta keep (fork .r keep keep)) drop) (fork .t (fork .beta (fork .r keep keep) (fork .r keep keep)) drop)
def d3_40 : Plan := fork .beta (fork .s (fork .t (fork .beta keep keep) drop) (fork .t (fork .beta keep keep) drop)) d3_39
def d3_41 : Plan := fork .s (fork .t (fork .beta keep keep) (fork .beta keep keep)) (fork .t (fork .beta keep (fork .r keep keep)) (fork .beta keep keep))
def d3_42 : Plan := fork .t (fork .beta (fork .r keep keep) (fork .r keep keep)) (fork .beta keep (fork .r keep keep))
def d3_43 : Plan := fork .beta d3_41 (fork .s (fork .t (fork .beta keep (fork .r keep keep)) (fork .beta keep keep)) d3_42)
def d3_44 : Plan := fork .s (fork .t (fork .beta (fork .r keep keep) (fork .r keep keep)) drop) (fork .t (fork .beta (fork .r keep keep) (fork .r keep keep)) drop)
def d3_45 : Plan := fork .beta (fork .s (fork .t (fork .beta d3_29 d3_29) drop) (fork .t d3_40 drop)) (fork .s (fork .t d3_43 drop) (fork .t (fork .beta d3_44 d3_44) drop))
def d3_46 : Plan := fork .beta (fork .s (fork .t (fork .beta keep keep) drop) (fork .t (fork .beta keep keep) drop)) d3_44
def d3_47 : Plan := fork .beta (fork .s (fork .t (fork .beta keep drop) drop) drop) (fork .s (fork .t (fork .beta drop drop) drop) drop)
def d3_48 : Plan := fork .s (fork .t (fork .beta d3_44 d3_44) drop) (fork .t (fork .beta (fork .s drop drop) drop) drop)
def d3_49 : Plan := fork .s (fork .beta (fork .s (fork .t d3_46 drop) (fork .t d3_47 drop)) d3_48) (fork .beta drop drop)
def low5 : Plan := (fork .s (fork .s d3_38 d3_45) d3_49)
theorem low5_ok : check .low low5 (root .low 5) = true := by decide +kernel
theorem low5_count : numDrop low5 = 49 ∧ numKeep low5 = 160 := by decide +kernel
def d3_50 : Plan := fork .t (fork .beta (fork .r keep keep) (fork .r keep keep)) (fork .beta (fork .r keep keep) (fork .r keep keep))
def d3_51 : Plan := fork .t (fork .beta (fork .s d3_50 d3_50) (fork .s d3_50 d3_50)) (fork .beta (fork .s (fork .t drop drop) drop) (fork .s (fork .t drop drop) drop))
def d3_52 : Plan := fork .s (fork .t (fork .beta (fork .s d3_50 d3_50) (fork .s d3_50 d3_50)) (fork .beta d3_44 d3_44)) d3_51
def d3_53 : Plan := fork .t (fork .beta (fork .s d3_50 d3_50) (fork .s d3_50 d3_50)) (fork .beta (fork .s drop drop) drop)
def d3_54 : Plan := fork .s (fork .t (fork .beta (fork .s d3_50 d3_50) (fork .s d3_50 d3_50)) (fork .beta d3_44 d3_44)) d3_53
def d3_55 : Plan := fork .s (fork .t (fork .beta (fork .r keep keep) (fork .r keep keep)) (fork .beta drop drop)) (fork .t (fork .beta (fork .r keep keep) (fork .r keep keep)) drop)
def d3_56 : Plan := fork .s (fork .t (fork .beta (fork .s d3_50 d3_50) (fork .s d3_50 d3_50)) drop) (fork .t (fork .beta d3_55 d3_44) drop)
def d3_57 : Plan := fork .s (fork .t (fork .beta (fork .s d3_50 d3_50) (fork .s d3_50 d3_50)) drop) (fork .t (fork .beta d3_44 d3_44) drop)
def d3_58 : Plan := fork .beta (fork .s (fork .t (fork .beta (fork .r drop keep) (fork .r drop drop)) drop) drop) (fork .s (fork .t (fork .beta (fork .r drop drop) drop) drop) drop)
def d3_59 : Plan := fork .s (fork .t (fork .beta d3_44 d3_44) drop) (fork .t (fork .beta (fork .s (fork .t drop drop) drop) drop) drop)
def d3_60 : Plan := fork .s (fork .beta (fork .s (fork .t (fork .beta d3_44 d3_44) drop) (fork .t d3_58 drop)) d3_59) (fork .beta drop drop)
def low6 : Plan := (fork .s (fork .s (fork .beta d3_52 d3_54) (fork .beta d3_56 d3_57)) d3_60)
theorem low6_ok : check .low low6 (root .low 6) = true := by decide +kernel
theorem low6_count : numDrop low6 = 58 ∧ numKeep low6 = 289 := by decide +kernel
def d3_61 : Plan := fork .s (fork .t (fork .r keep keep) (fork .r keep keep)) (fork .t (fork .r keep keep) (fork .r keep keep))
def d3_62 : Plan := fork .beta (fork .s (fork .t (fork .r keep keep) drop) (fork .t (fork .r keep keep) drop)) (fork .s (fork .t (fork .r keep keep) drop) (fork .t (fork .r keep keep) drop))
def d3_63 : Plan := fork .beta (fork .s (fork .t (fork .r drop drop) drop) drop) (fork .s (fork .t (fork .r drop drop) drop) drop)
def d3_64 : Plan := fork .t (fork .beta d3_61 d3_61) (fork .beta (fork .s (fork .t drop drop) drop) (fork .s (fork .t drop drop) drop))
def d3_65 : Plan := fork .beta (fork .s (fork .t (fork .beta d3_61 d3_61) d3_62) (fork .t (fork .beta d3_61 d3_61) d3_63)) (fork .s (fork .t (fork .beta d3_61 d3_61) d3_62) d3_64)
def d3_66 : Plan := fork .s (fork .t (fork .r keep keep) (fork .r drop keep)) (fork .t (fork .r keep keep) drop)
def d3_67 : Plan := fork .s (fork .t (fork .r keep (fork .beta keep keep)) (fork .r drop drop)) (fork .t (fork .r keep (fork .beta keep keep)) drop)
def d3_68 : Plan := fork .s (fork .t (fork .r keep keep) (fork .r keep keep)) (fork .t (fork .r keep (fork .beta keep keep)) (fork .r keep keep))
def d3_69 : Plan := fork .s (fork .t (fork .r keep (fork .beta keep keep)) (fork .r keep keep)) (fork .t (fork .r keep (fork .beta keep keep)) (fork .r keep keep))
def d3_70 : Plan := fork .s (fork .t (fork .r keep (fork .beta keep keep)) drop) (fork .t (fork .r keep (fork .beta keep keep)) drop)
def d3_71 : Plan := fork .beta (fork .s (fork .t (fork .beta d3_61 d3_61) drop) (fork .t (fork .beta d3_66 d3_67) drop)) (fork .s (fork .t (fork .beta d3_68 d3_69) drop) (fork .t (fork .beta d3_67 d3_70) drop))
def d3_72 : Plan := fork .t (fork .beta d3_61 d3_68) (fork .beta (fork .s (fork .t drop drop) drop) (fork .s (fork .t drop drop) drop))
def d3_73 : Plan := fork .s (fork .t (fork .r keep keep) (fork .r keep keep)) (fork .t (fork .r keep (fork .beta keep keep)) (fork .r keep (fork .beta keep keep)))
def d3_74 : Plan := fork .s (fork .t (fork .beta d3_61 d3_61) d3_62) (fork .t (fork .beta d3_68 d3_73) (fork .beta drop drop))
def d3_75 : Plan := fork .s (fork .t (fork .r keep (fork .beta keep keep)) (fork .r keep (fork .beta keep keep))) (fork .t (fork .r keep (fork .beta keep keep)) (fork .r keep (fork .beta keep keep)))
def d3_76 : Plan := fork .s (fork .t (fork .r keep (fork .beta keep keep)) drop) (fork .t (fork .r (fork .beta keep keep) (fork .beta keep keep)) drop)
def d3_77 : Plan := fork .s (fork .t (fork .r (fork .beta keep keep) (fork .beta keep keep)) drop) (fork .t (fork .r (fork .beta keep keep) (fork .beta keep (fork .s keep keep))) drop)
def d3_78 : Plan := fork .beta (fork .s (fork .t (fork .beta d3_69 d3_75) drop) (fork .t (fork .beta d3_70 d3_70) drop)) (fork .s (fork .t (fork .beta d3_75 d3_75) drop) (fork .t (fork .beta d3_76 d3_77) drop))
def d3_79 : Plan := fork .beta (fork .s d3_65 d3_71) (fork .s (fork .beta (fork .s (fork .t (fork .beta d3_61 d3_61) d3_62) d3_72) d3_74) d3_78)
def d3_80 : Plan := fork .s (fork .t (fork .r keep (fork .beta keep keep)) drop) (fork .t (fork .r keep keep) drop)
def d3_81 : Plan := fork .beta (fork .s (fork .t (fork .r keep keep) drop) (fork .t (fork .r keep keep) drop)) d3_80
def d3_82 : Plan := fork .beta (fork .s (fork .t (fork .r keep keep) drop) drop) (fork .s (fork .t (fork .r keep keep) drop) drop)
def d3_83 : Plan := fork .beta (fork .s (fork .t (fork .r drop keep) drop) drop) (fork .s (fork .t (fork .r drop drop) drop) drop)
def d3_84 : Plan := fork .beta (fork .s (fork .t d3_81 drop) (fork .t d3_82 drop)) (fork .s (fork .t (fork .beta d3_70 d3_70) drop) (fork .t d3_83 drop))
def d3_85 : Plan := fork .t (fork .beta (fork .s (fork .t (fork .r drop drop) drop) drop) (fork .s drop drop)) drop
def d3_86 : Plan := fork .s (fork .t (fork .r (fork .beta keep keep) (fork .beta keep keep)) drop) (fork .t (fork .r (fork .beta keep keep) (fork .beta keep keep)) drop)
def d3_87 : Plan := fork .t (fork .r (fork .beta keep keep) (fork .beta (fork .s keep keep) (fork .s keep keep))) drop
def d3_88 : Plan := fork .t (fork .r (fork .beta keep keep) (fork .beta (fork .s keep drop) (fork .s keep drop))) drop
def d3_89 : Plan := fork .s (fork .t (fork .beta d3_86 (fork .s d3_87 d3_88)) drop) (fork .t (fork .beta drop drop) drop)
def d3_90 : Plan := fork .s (fork .beta (fork .s (fork .t (fork .beta d3_70 d3_70) drop) d3_85) d3_89) (fork .beta drop drop)
def low7 : Plan := (fork .s d3_79 (fork .beta (fork .s d3_84 (fork .beta drop drop)) d3_90))
theorem low7_ok : check .low low7 (root .low 7) = true := by decide +kernel
theorem low7_count : numDrop low7 = 113 ∧ numKeep low7 = 352 := by decide +kernel
def d3_91 : Plan := fork .t (fork .r (fork .beta keep keep) (fork .beta (fork .s keep keep) (fork .s keep keep))) (fork .r (fork .beta keep keep) (fork .beta (fork .s keep keep) (fork .s keep keep)))
def d3_92 : Plan := fork .t (fork .beta (fork .s d3_91 d3_91) (fork .s d3_91 d3_91)) (fork .beta (fork .s d3_87 d3_87) (fork .s d3_87 d3_87))
def d3_93 : Plan := fork .r (fork .beta (fork .s keep keep) (fork .s keep keep)) (fork .beta (fork .s keep keep) (fork .s keep keep))
def d3_94 : Plan := fork .t d3_93 (fork .r (fork .beta keep keep) (fork .beta (fork .s keep keep) (fork .s keep keep)))
def d3_95 : Plan := fork .t (fork .r (fork .beta keep drop) (fork .beta (fork .s keep drop) (fork .s keep drop))) drop
def d3_96 : Plan := fork .t (fork .beta (fork .s d3_91 d3_94) (fork .s d3_91 d3_91)) (fork .beta (fork .s d3_88 drop) (fork .s d3_95 drop))
def d3_97 : Plan := fork .t (fork .r (fork .beta drop drop) (fork .beta (fork .s keep drop) (fork .s keep drop))) drop
def d3_98 : Plan := fork .beta (fork .s d3_97 drop) (fork .s (fork .t (fork .r drop (fork .beta (fork .s keep drop) drop)) drop) drop)
def d3_99 : Plan := fork .beta (fork .s d3_92 d3_96) (fork .s d3_92 (fork .t (fork .beta (fork .s d3_91 d3_91) (fork .s d3_91 d3_91)) d3_98))
def d3_100 : Plan := fork .t d3_93 (fork .r (fork .beta keep keep) (fork .beta (fork .s keep drop) (fork .s keep drop)))
def d3_101 : Plan := fork .t d3_93 (fork .r (fork .beta keep drop) (fork .beta (fork .s keep drop) (fork .s keep drop)))
def d3_102 : Plan := fork .t (fork .beta (fork .s d3_100 (fork .t d3_93 drop)) (fork .s d3_101 (fork .t d3_93 drop))) drop
def d3_103 : Plan := fork .t d3_93 (fork .r (fork .beta drop drop) (fork .beta (fork .s keep drop) (fork .s keep drop)))
def d3_104 : Plan := fork .s (fork .t d3_93 (fork .r drop (fork .beta (fork .s drop drop) drop))) (fork .t d3_93 drop)
def d3_105 : Plan := fork .s (fork .t (fork .beta (fork .s d3_94 d3_94) (fork .s d3_94 d3_94)) drop) (fork .t (fork .beta (fork .s d3_103 (fork .t d3_93 drop)) d3_104) drop)
def d3_106 : Plan := fork .beta (fork .s (fork .t (fork .beta (fork .s d3_94 d3_94) (fork .s d3_94 d3_94)) drop) d3_102) d3_105
def d3_107 : Plan := fork .beta (fork .s (fork .t (fork .r drop (fork .beta drop drop)) drop) drop) (fork .s (fork .t (fork .r drop drop) drop) drop)
def d3_108 : Plan := fork .t (fork .beta (fork .s d3_91 d3_91) (fork .s d3_91 d3_91)) (fork .beta (fork .s d3_87 d3_87) (fork .s d3_87 d3_88))
def d3_109 : Plan := fork .r (fork .beta keep (fork .s keep keep)) (fork .beta (fork .s keep keep) (fork .s keep keep))
def d3_110 : Plan := fork .t (fork .beta (fork .s d3_91 d3_94) (fork .s d3_91 (fork .t d3_93 d3_109))) (fork .beta (fork .s (fork .t drop drop) drop) (fork .s (fork .t drop drop) drop))
def d3_111 : Plan := fork .beta (fork .s d3_92 (fork .t (fork .beta (fork .s d3_91 d3_91) (fork .s d3_91 d3_91)) d3_107)) (fork .s d3_108 d3_110)
def d3_112 : Plan := fork .t (fork .beta (fork .s d3_94 (fork .t d3_93 d3_93)) (fork .s d3_94 (fork .t d3_93 d3_93))) drop
def d3_113 : Plan := fork .beta (fork .s (fork .t d3_93 (fork .r drop drop)) (fork .t d3_93 drop)) (fork .s (fork .t d3_93 (fork .r drop drop)) (fork .t d3_93 drop))
def d3_114 : Plan := fork .r (fork .beta (fork .s keep drop) (fork .s keep drop)) (fork .beta (fork .s keep keep) (fork .s keep keep))
def d3_115 : Plan := fork .r (fork .beta (fork .s keep drop) (fork .s keep drop)) (fork .beta (fork .s keep drop) (fork .s keep drop))
def d3_116 : Plan := fork .beta (fork .s (fork .t d3_93 d3_93) (fork .t d3_93 d3_114)) (fork .s (fork .t d3_93 d3_93) (fork .t d3_93 d3_115))
def d3_117 : Plan := fork .beta (fork .s (fork .t d3_93 drop) (fork .t d3_93 drop)) (fork .s (fork .t d3_93 drop) (fork .t d3_93 drop))
def d3_118 : Plan := fork .beta (fork .s d3_112 (fork .t d3_113 drop)) (fork .s (fork .t d3_116 drop) (fork .t d3_117 drop))
def d3_119 : Plan := fork .s (fork .t d3_117 drop) (fork .t (fork .beta (fork .s d3_88 drop) (fork .s d3_88 drop)) drop)
def d3_120 : Plan := fork .s (fork .t d3_117 drop) (fork .t (fork .beta (fork .s (fork .t d3_115 drop) drop) (fork .s d3_97 drop)) drop)
def d3_121 : Plan := fork .r (fork .beta (fork .s keep keep) (fork .s keep drop)) (fork .beta (fork .s keep keep) (fork .s keep keep))
def d3_122 : Plan := fork .beta (fork .s (fork .t d3_93 drop) (fork .t d3_121 drop)) (fork .s (fork .t d3_93 drop) (fork .t d3_115 drop))
def d3_123 : Plan := fork .beta (fork .s (fork .t d3_117 drop) (fork .t d3_107 drop)) (fork .s (fork .t d3_122 drop) d3_85)
def d3_124 : Plan := fork .beta (fork .s (fork .beta d3_119 d3_120) (fork .beta drop drop)) (fork .s d3_123 (fork .beta drop drop))
def low8 : Plan := (fork .s (fork .beta (fork .s d3_99 d3_106) (fork .s d3_111 d3_118)) d3_124)
theorem low8_ok : check .low low8 (root .low 8) = true := by decide +kernel
theorem low8_count : numDrop low8 = 162 ∧ numKeep low8 = 999 := by decide +kernel
def d3_125 : Plan := fork .beta (fork .r (fork .s keep keep) (fork .s (fork .t keep keep) (fork .t keep keep))) (fork .r (fork .s keep keep) (fork .s (fork .t keep keep) (fork .t keep keep)))
def d3_126 : Plan := fork .s (fork .t (fork .r keep keep) keep) (fork .t (fork .r keep keep) (fork .r keep keep))
def d3_127 : Plan := fork .beta (fork .r (fork .s keep keep) (fork .s keep (fork .t keep keep))) (fork .r (fork .s keep keep) (fork .s keep keep))
def d3_128 : Plan := fork .t (fork .r (fork .beta d3_61 d3_61) d3_125) (fork .r (fork .beta d3_61 d3_126) d3_127)
def d3_129 : Plan := fork .t (fork .r (fork .beta d3_61 d3_61) d3_125) (fork .r (fork .beta d3_61 d3_61) d3_125)
def d3_130 : Plan := fork .r (fork .beta d3_126 (fork .s (fork .t keep keep) (fork .t (fork .r keep keep) keep))) d3_125
def d3_131 : Plan := fork .beta (fork .r (fork .s keep keep) (fork .s keep keep)) (fork .r (fork .s keep keep) (fork .s keep keep))
def d3_132 : Plan := fork .t (fork .r (fork .beta d3_61 d3_126) d3_125) (fork .r (fork .beta d3_126 (fork .s (fork .t keep keep) (fork .t keep keep))) d3_127)
def d3_133 : Plan := fork .beta (fork .s d3_128 d3_129) (fork .s (fork .t d3_130 (fork .r d3_3 d3_131)) d3_132)
def d3_134 : Plan := fork .beta (fork .s (fork .t (fork .r keep keep) keep) (fork .t (fork .r keep keep) drop)) (fork .s (fork .t keep keep) (fork .t keep drop))
def d3_135 : Plan := fork .beta (fork .s (fork .t keep keep) (fork .t keep drop)) (fork .s (fork .t keep keep) (fork .t keep drop))
def d3_136 : Plan := fork .beta (fork .s (fork .t (fork .r d3_134 d3_131) drop) (fork .t (fork .r d3_62 d3_131) drop)) (fork .s (fork .t (fork .r d3_135 d3_131) drop) (fork .t (fork .r d3_4 d3_131) drop))
def d3_137 : Plan := fork .beta d3_61 (fork .s (fork .t (fork .r keep keep) keep) (fork .t (fork .r keep keep) keep))
def d3_138 : Plan := fork .s (fork .t (fork .r (fork .beta d3_61 d3_61) d3_125) (fork .r d3_137 d3_125)) d3_129
def d3_139 : Plan := fork .beta (fork .r (fork .s keep drop) (fork .s keep keep)) (fork .r (fork .s keep drop) (fork .s keep keep))
def d3_140 : Plan := fork .r (fork .beta (fork .s (fork .t keep drop) drop) (fork .s (fork .t keep drop) drop)) d3_139
def d3_141 : Plan := fork .beta (fork .s (fork .t (fork .r d3_82 d3_131) drop) (fork .t (fork .r drop drop) drop)) (fork .s (fork .t d3_140 drop) (fork .t (fork .r drop drop) drop))
def d3_142 : Plan := fork .s (fork .t d3_133 d3_136) (fork .t (fork .beta (fork .s d3_129 d3_129) d3_138) d3_141)
def d3_143 : Plan := fork .beta (fork .s (fork .t keep keep) (fork .t (fork .r keep keep) keep)) (fork .s (fork .t keep keep) (fork .t keep keep))
def d3_144 : Plan := fork .s (fork .t (fork .r d3_3 d3_125) (fork .r d3_3 d3_131)) (fork .t (fork .r d3_143 d3_125) (fork .r d3_3 d3_131))
def d3_145 : Plan := fork .beta (fork .r (fork .s keep keep) (fork .s (fork .t keep keep) (fork .t keep keep))) (fork .r (fork .s keep keep) (fork .s keep (fork .t keep keep)))
def d3_146 : Plan := fork .s (fork .t (fork .r d3_3 d3_145) (fork .r d3_3 d3_131)) (fork .t (fork .r d3_3 d3_125) (fork .r d3_3 d3_131))
def d3_147 : Plan := fork .beta (fork .s (fork .t keep keep) (fork .t keep drop)) (fork .s (fork .t keep drop) (fork .t keep drop))
def d3_148 : Plan := fork .beta (fork .s (fork .t (fork .r d3_135 d3_131) drop) (fork .t (fork .r d3_4 d3_131) drop)) (fork .s (fork .t (fork .r d3_147 d3_131) drop) (fork .t (fork .r d3_4 d3_131) drop))
def d3_149 : Plan := fork .beta (fork .r (fork .s keep keep) (fork .s (fork .t keep keep) (fork .t keep keep))) (fork .r (fork .s keep keep) (fork .s keep keep))
def d3_150 : Plan := fork .s (fork .t d3_130 (fork .r d3_3 d3_127)) (fork .t (fork .r (fork .beta d3_61 d3_126) d3_125) (fork .r d3_143 d3_149))
def d3_151 : Plan := fork .beta (fork .r (fork .s keep drop) (fork .s keep keep)) (fork .r (fork .s keep drop) (fork .s keep drop))
def d3_152 : Plan := fork .r (fork .beta (fork .s (fork .t keep drop) drop) (fork .s (fork .t keep drop) drop)) d3_151
def d3_153 : Plan := fork .beta (fork .r (fork .s keep drop) (fork .s keep drop)) (fork .r (fork .s keep drop) (fork .s keep drop))
def d3_154 : Plan := fork .r (fork .beta (fork .s (fork .t keep drop) drop) (fork .s (fork .t drop drop) drop)) d3_153
def d3_155 : Plan := fork .beta (fork .s (fork .t d3_152 drop) (fork .t drop drop)) (fork .s (fork .t d3_154 drop) (fork .t drop drop))
def d3_156 : Plan := fork .s (fork .t (fork .beta d3_144 d3_146) d3_148) (fork .t (fork .beta d3_150 d3_144) d3_155)
def d3_157 : Plan := fork .s (fork .t (fork .r keep keep) (fork .r keep keep)) (fork .t (fork .r keep keep) drop)
def d3_158 : Plan := fork .beta (fork .r (fork .s keep keep) (fork .s (fork .t keep keep) (fork .t keep keep))) (fork .r (fork .s keep keep) (fork .s (fork .t keep keep) (fork .t keep drop)))
def d3_159 : Plan := fork .t (fork .r (fork .beta d3_61 d3_61) d3_125) (fork .r (fork .beta d3_157 d3_157) d3_158)
def d3_160 : Plan := fork .beta (fork .r (fork .s keep keep) (fork .s (fork .t keep drop) keep)) (fork .r (fork .s keep keep) (fork .s (fork .t keep drop) keep))
def d3_161 : Plan := fork .beta (fork .r (fork .s keep keep) (fork .s (fork .t keep keep) (fork .t keep drop))) (fork .r (fork .s keep keep) (fork .s (fork .t keep keep) (fork .t keep drop)))
def d3_162 : Plan := fork .t (fork .r (fork .beta d3_61 d3_61) d3_125) (fork .r (fork .beta d3_157 d3_157) d3_161)
def d3_163 : Plan := fork .beta (fork .s d3_159 (fork .t (fork .r (fork .beta d3_61 d3_61) d3_125) (fork .r d3_62 d3_160))) (fork .s d3_162 (fork .t (fork .r (fork .beta d3_61 d3_61) d3_125) (fork .r d3_62 d3_131)))
def d3_164 : Plan := fork .beta (fork .r (fork .s keep keep) (fork .s keep keep)) (fork .r (fork .s keep drop) (fork .s keep keep))
def d3_165 : Plan := fork .s (fork .t (fork .r (fork .beta d3_61 d3_61) d3_125) (fork .r d3_82 d3_164)) (fork .t (fork .r (fork .beta d3_61 d3_61) d3_125) (fork .r drop drop))
def d3_166 : Plan := fork .s (fork .t (fork .r (fork .beta d3_61 d3_61) d3_125) (fork .r d3_82 d3_139)) (fork .t (fork .r (fork .beta d3_61 d3_61) d3_125) drop)
def d3_167 : Plan := fork .beta (fork .r (fork .s keep keep) (fork .s (fork .t keep keep) keep)) (fork .r (fork .s keep keep) (fork .s keep keep))
def d3_168 : Plan := fork .beta (fork .s (fork .t (fork .r keep keep) drop) (fork .t (fork .r keep keep) drop)) (fork .s (fork .t keep drop) (fork .t keep drop))
def d3_169 : Plan := fork .s (fork .t (fork .r (fork .beta d3_61 d3_61) d3_125) (fork .r d3_134 d3_167)) (fork .t (fork .r (fork .beta d3_61 d3_61) d3_125) (fork .r d3_168 d3_131))
def d3_170 : Plan := fork .beta (fork .s (fork .t (fork .r keep keep) keep) (fork .t (fork .r keep keep) keep)) (fork .s (fork .t keep keep) (fork .t keep keep))
def d3_171 : Plan := fork .s (fork .t (fork .r d3_170 d3_125) (fork .r d3_135 d3_131)) (fork .t (fork .r d3_170 d3_125) (fork .r d3_4 d3_131))
def d3_172 : Plan := fork .beta (fork .s (fork .t (fork .r keep keep) drop) drop) (fork .s (fork .t keep drop) drop)
def d3_173 : Plan := fork .s (fork .t (fork .r keep keep) (fork .r keep keep)) (fork .t (fork .r keep keep) keep)
def d3_174 : Plan := fork .s (fork .t (fork .r (fork .beta d3_61 d3_61) d3_125) (fork .r d3_172 d3_153)) (fork .t (fork .r (fork .beta d3_61 d3_173) d3_125) drop)
def d3_175 : Plan := fork .r (fork .beta (fork .s (fork .t keep drop) drop) (fork .s (fork .t keep drop) drop)) d3_153
def d3_176 : Plan := fork .beta d3_174 (fork .s (fork .t (fork .r d3_170 d3_125) d3_175) (fork .t (fork .r d3_170 d3_125) drop))
def d3_177 : Plan := fork .beta (fork .s (fork .t d3_163 drop) (fork .t (fork .beta d3_165 d3_166) drop)) (fork .s (fork .t (fork .beta d3_169 d3_171) drop) (fork .t d3_176 drop))
def d3_178 : Plan := fork .s (fork .t (fork .r d3_3 d3_131) (fork .r d3_3 d3_131)) (fork .t (fork .r d3_3 d3_145) (fork .r d3_3 d3_131))
def d3_179 : Plan := fork .s (fork .t (fork .r d3_3 d3_131) (fork .r d3_3 d3_131)) (fork .t (fork .r d3_3 d3_131) (fork .r d3_3 d3_131))
def d3_180 : Plan := fork .beta (fork .s (fork .t (fork .r d3_4 d3_131) drop) (fork .t (fork .r d3_4 d3_131) drop)) (fork .s (fork .t (fork .r d3_4 d3_131) drop) (fork .t (fork .r d3_4 d3_131) drop))
def d3_181 : Plan := fork .s (fork .t (fork .r d3_3 d3_125) (fork .r d3_3 d3_131)) (fork .t (fork .r d3_3 d3_125) (fork .r d3_3 d3_131))
def d3_182 : Plan := fork .r (fork .beta (fork .s (fork .t drop drop) drop) (fork .s (fork .t drop drop) drop)) d3_153
def d3_183 : Plan := fork .beta (fork .r (fork .s keep drop) (fork .s keep drop)) (fork .r drop (fork .s keep drop))
def d3_184 : Plan := fork .beta (fork .s (fork .t d3_182 drop) (fork .t drop drop)) (fork .s (fork .t (fork .r (fork .beta drop drop) d3_183) drop) (fork .t drop drop))
def d3_185 : Plan := fork .s (fork .t (fork .beta d3_178 d3_179) d3_180) (fork .t (fork .beta d3_181 d3_181) d3_184)
def d3_186 : Plan := fork .beta (fork .r (fork .s keep keep) (fork .s keep keep)) (fork .r (fork .s keep keep) (fork .s (fork .t keep keep) (fork .t keep keep)))
def d3_187 : Plan := fork .beta (fork .r (fork .s keep keep) (fork .s keep keep)) (fork .r (fork .s keep keep) (fork .s keep (fork .t keep keep)))
def d3_188 : Plan := fork .s (fork .t (fork .r d3_3 d3_186) (fork .r d3_3 d3_187)) (fork .t (fork .r d3_3 d3_131) (fork .r d3_3 d3_131))
def d3_189 : Plan := fork .beta (fork .r (fork .s keep keep) (fork .s keep (fork .t keep keep))) (fork .r (fork .s keep keep) (fork .s keep (fork .t keep keep)))
def d3_190 : Plan := fork .s (fork .t (fork .r d3_3 d3_125) (fork .r d3_3 d3_189)) (fork .t (fork .r d3_3 d3_125) (fork .r d3_3 d3_125))
def d3_191 : Plan := fork .beta (fork .r (fork .s keep keep) (fork .s keep (fork .t drop drop))) (fork .r (fork .s keep drop) (fork .s keep (fork .t drop drop)))
def d3_192 : Plan := fork .beta (fork .s (fork .t (fork .r d3_4 d3_131) drop) (fork .t (fork .r d3_4 d3_131) drop)) (fork .s (fork .t (fork .r d3_4 d3_131) drop) (fork .t (fork .r d3_15 d3_191) drop))
def d3_193 : Plan := fork .beta (fork .r (fork .s keep keep) (fork .s (fork .t keep keep) keep)) (fork .r (fork .s keep keep) (fork .s (fork .t keep keep) (fork .t keep keep)))
def d3_194 : Plan := fork .s (fork .t (fork .r d3_3 d3_125) (fork .r d3_3 d3_193)) (fork .t (fork .r d3_3 d3_125) (fork .r d3_135 d3_161))
def d3_195 : Plan := fork .beta (fork .s (fork .t (fork .r drop (fork .beta (fork .r drop drop) drop)) drop) drop) (fork .s (fork .t (fork .r drop drop) drop) drop)
def d3_196 : Plan := fork .s (fork .t (fork .beta d3_188 d3_190) d3_192) (fork .t (fork .beta d3_181 d3_194) d3_195)
def d3_197 : Plan := fork .s (fork .t (fork .r d3_3 d3_125) (fork .r d3_4 d3_131)) (fork .t (fork .r d3_3 d3_125) (fork .r d3_4 d3_131))
def d3_198 : Plan := fork .t (fork .r d3_3 d3_125) (fork .r (fork .beta (fork .s (fork .t drop drop) drop) (fork .s drop drop)) d3_153)
def d3_199 : Plan := fork .r (fork .beta drop drop) (fork .beta (fork .r drop (fork .s keep drop)) (fork .r drop drop))
def d3_200 : Plan := fork .beta (fork .s d3_198 (fork .t (fork .r d3_3 d3_125) drop)) (fork .s (fork .t (fork .r d3_3 d3_125) d3_199) (fork .t (fork .r d3_3 d3_125) drop))
def d3_201 : Plan := fork .beta (fork .r (fork .s keep keep) (fork .s keep keep)) (fork .r (fork .s keep keep) (fork .s (fork .t keep drop) (fork .t keep drop)))
def d3_202 : Plan := fork .s (fork .t (fork .r d3_3 d3_125) (fork .r d3_4 d3_201)) (fork .t (fork .r d3_3 d3_125) (fork .r d3_4 d3_201))
def d3_203 : Plan := fork .beta (fork .r (fork .s keep keep) (fork .s (fork .t keep drop) (fork .t keep drop))) (fork .r (fork .s keep keep) (fork .s (fork .t keep drop) (fork .t keep drop)))
def d3_204 : Plan := fork .beta (fork .r (fork .s keep drop) (fork .s (fork .t keep drop) (fork .t drop drop))) (fork .r (fork .s keep drop) (fork .s (fork .t keep drop) drop))
def d3_205 : Plan := fork .s (fork .t (fork .r d3_3 d3_125) (fork .r d3_4 d3_203)) (fork .t (fork .r d3_3 d3_125) (fork .r d3_15 d3_204))
def d3_206 : Plan := fork .s (fork .t (fork .r d3_3 d3_125) (fork .r drop (fork .beta drop drop))) (fork .t (fork .r d3_3 d3_125) drop)
def d3_207 : Plan := fork .s (fork .t (fork .r d3_3 d3_125) (fork .r drop drop)) (fork .t (fork .r d3_135 d3_161) drop)
def d3_208 : Plan := fork .s (fork .t (fork .beta d3_202 d3_205) drop) (fork .t (fork .beta d3_206 d3_207) drop)
def d3_209 : Plan := fork .beta (fork .s (fork .t (fork .beta d3_197 d3_197) drop) (fork .t d3_200 drop)) d3_208
def d3_210 : Plan := fork .beta (fork .s (fork .beta d3_142 d3_156) d3_177) (fork .s (fork .beta d3_185 d3_196) d3_209)
def d3_211 : Plan := fork .beta (fork .r (fork .s keep keep) (fork .s (fork .t keep keep) keep)) (fork .r (fork .s keep keep) (fork .s (fork .t keep keep) keep))
def d3_212 : Plan := fork .s (fork .t (fork .r (fork .beta d3_157 d3_157) d3_211) drop) (fork .t (fork .r d3_62 d3_131) drop)
def d3_213 : Plan := fork .beta (fork .s (fork .t (fork .r keep keep) drop) (fork .t (fork .r drop drop) drop)) (fork .s (fork .t (fork .r keep keep) drop) (fork .t drop drop))
def d3_214 : Plan := fork .beta (fork .s (fork .t (fork .r d3_213 d3_131) drop) (fork .t (fork .r drop drop) drop)) (fork .s (fork .t (fork .r d3_82 d3_164) drop) (fork .t (fork .r drop drop) drop))
def d3_215 : Plan := fork .beta d3_157 (fork .s (fork .t (fork .r keep keep) keep) (fork .t (fork .r keep keep) drop))
def d3_216 : Plan := fork .beta (fork .s (fork .t (fork .r keep keep) drop) (fork .t keep drop)) (fork .s (fork .t keep drop) (fork .t keep drop))
def d3_217 : Plan := fork .beta (fork .s (fork .t (fork .r d3_215 d3_211) drop) (fork .t (fork .r d3_216 d3_131) drop)) (fork .s (fork .t (fork .r d3_135 d3_211) drop) (fork .t (fork .r d3_4 d3_131) drop))
def d3_218 : Plan := fork .beta (fork .s (fork .t d3_152 drop) (fork .t (fork .r drop drop) drop)) (fork .s (fork .t d3_175 drop) (fork .t drop drop))
def d3_219 : Plan := fork .beta (fork .s (fork .t (fork .beta d3_212 d3_212) drop) (fork .t d3_214 drop)) (fork .s (fork .t d3_217 drop) (fork .t d3_218 drop))
def d3_220 : Plan := fork .s d3_219 (fork .beta (fork .s (fork .t drop drop) drop) (fork .s (fork .t drop drop) drop))
def d3_221 : Plan := fork .beta (fork .r (fork .s keep keep) (fork .s (fork .t keep keep) keep)) (fork .r (fork .s keep keep) (fork .s (fork .t keep keep) (fork .t keep drop)))
def d3_222 : Plan := fork .beta (fork .r (fork .s keep keep) (fork .s keep keep)) (fork .r (fork .s keep keep) (fork .s (fork .t keep drop) keep))
def d3_223 : Plan := fork .beta (fork .s (fork .t (fork .r d3_147 d3_221) drop) (fork .t (fork .r d3_4 d3_131) drop)) (fork .s (fork .t (fork .r d3_4 d3_203) drop) (fork .t (fork .r d3_4 d3_222) drop))
def d3_224 : Plan := fork .r (fork .beta (fork .s drop drop) drop) (fork .beta (fork .r drop (fork .s keep drop)) (fork .r drop drop))
def d3_225 : Plan := fork .beta (fork .s (fork .t d3_175 drop) (fork .t drop drop)) (fork .s (fork .t d3_224 drop) drop)
def d3_226 : Plan := fork .beta (fork .s (fork .t keep drop) (fork .t keep drop)) (fork .s (fork .t keep drop) drop)
def d3_227 : Plan := fork .beta (fork .r (fork .s keep drop) (fork .s (fork .t keep drop) (fork .t keep drop))) (fork .r (fork .s keep drop) (fork .s (fork .t keep drop) drop))
def d3_228 : Plan := fork .beta (fork .s (fork .t (fork .r d3_4 d3_203) drop) (fork .t (fork .r d3_4 d3_203) drop)) (fork .s (fork .t (fork .r d3_4 d3_203) drop) (fork .t (fork .r d3_226 d3_227) drop))
def d3_229 : Plan := fork .beta (fork .s (fork .t d3_223 drop) (fork .t d3_225 drop)) (fork .s (fork .t d3_228 drop) (fork .t d3_195 drop))
def d3_230 : Plan := fork .s d3_229 (fork .beta (fork .s (fork .t drop drop) drop) (fork .s (fork .t drop drop) drop))
def low9 : Plan := (fork .s d3_210 (fork .beta d3_220 d3_230))
theorem low9_ok : check .low low9 (root .low 9) = true := by decide +kernel
theorem low9_count : numDrop low9 = 487 ∧ numKeep low9 = 2805 := by decide +kernel
end AGlob.Entry
