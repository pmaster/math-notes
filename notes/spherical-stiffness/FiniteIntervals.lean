import Mathlib

/- Generated finite certificate. Recreate with generate_finite_intervals.py. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem finite_interval_certificate :
    ∀ m : ℕ, 1328 ≤ m → m ≤ 396740 →
      ∃ p : ℕ, Nat.Prime p ∧ m + 2 < p ∧ 41 * (p - 1) < 42 * m := by
  intro m hlo hhi
  by_cases h0 : m ≤ 20608
  ·
    by_cases h1 : m ≤ 4868
    ·
      by_cases h2 : m ≤ 2464
      ·
        by_cases h3 : m ≤ 1786
        ·
          by_cases h4 : m ≤ 1528
          ·
            by_cases h5 : m ≤ 1406
            ·
              by_cases h6 : m ≤ 1358
              ·
                refine ⟨1361, by norm_num, by omega, by omega⟩
              ·
                by_cases h7 : m ≤ 1378
                ·
                  refine ⟨1381, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨1409, by norm_num, by omega, by omega⟩
            ·
              by_cases h8 : m ≤ 1468
              ·
                by_cases h9 : m ≤ 1436
                ·
                  refine ⟨1439, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨1471, by norm_num, by omega, by omega⟩
              ·
                by_cases h10 : m ≤ 1496
                ·
                  refine ⟨1499, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨1531, by norm_num, by omega, by omega⟩
          ·
            by_cases h11 : m ≤ 1666
            ·
              by_cases h12 : m ≤ 1598
              ·
                by_cases h13 : m ≤ 1564
                ·
                  refine ⟨1567, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨1601, by norm_num, by omega, by omega⟩
              ·
                by_cases h14 : m ≤ 1634
                ·
                  refine ⟨1637, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨1669, by norm_num, by omega, by omega⟩
            ·
              by_cases h15 : m ≤ 1730
              ·
                by_cases h16 : m ≤ 1696
                ·
                  refine ⟨1699, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨1733, by norm_num, by omega, by omega⟩
              ·
                by_cases h17 : m ≤ 1756
                ·
                  refine ⟨1759, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨1789, by norm_num, by omega, by omega⟩
        ·
          by_cases h18 : m ≤ 2084
          ·
            by_cases h19 : m ≤ 1910
            ·
              by_cases h20 : m ≤ 1828
              ·
                refine ⟨1831, by norm_num, by omega, by omega⟩
              ·
                by_cases h21 : m ≤ 1870
                ·
                  refine ⟨1873, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨1913, by norm_num, by omega, by omega⟩
            ·
              by_cases h22 : m ≤ 1994
              ·
                by_cases h23 : m ≤ 1948
                ·
                  refine ⟨1951, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨1997, by norm_num, by omega, by omega⟩
              ·
                by_cases h24 : m ≤ 2036
                ·
                  refine ⟨2039, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨2087, by norm_num, by omega, by omega⟩
          ·
            by_cases h25 : m ≤ 2270
            ·
              by_cases h26 : m ≤ 2176
              ·
                by_cases h27 : m ≤ 2128
                ·
                  refine ⟨2131, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨2179, by norm_num, by omega, by omega⟩
              ·
                by_cases h28 : m ≤ 2218
                ·
                  refine ⟨2221, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨2273, by norm_num, by omega, by omega⟩
            ·
              by_cases h29 : m ≤ 2354
              ·
                by_cases h30 : m ≤ 2308
                ·
                  refine ⟨2311, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨2357, by norm_num, by omega, by omega⟩
              ·
                by_cases h31 : m ≤ 2408
                ·
                  refine ⟨2411, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨2467, by norm_num, by omega, by omega⟩
      ·
        by_cases h32 : m ≤ 3410
        ·
          by_cases h33 : m ≤ 2876
          ·
            by_cases h34 : m ≤ 2630
            ·
              by_cases h35 : m ≤ 2518
              ·
                refine ⟨2521, by norm_num, by omega, by omega⟩
              ·
                by_cases h36 : m ≤ 2576
                ·
                  refine ⟨2579, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨2633, by norm_num, by omega, by omega⟩
            ·
              by_cases h37 : m ≤ 2750
              ·
                by_cases h38 : m ≤ 2690
                ·
                  refine ⟨2693, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨2753, by norm_num, by omega, by omega⟩
              ·
                by_cases h39 : m ≤ 2816
                ·
                  refine ⟨2819, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨2879, by norm_num, by omega, by omega⟩
          ·
            by_cases h40 : m ≤ 3134
            ·
              by_cases h41 : m ≤ 2998
              ·
                by_cases h42 : m ≤ 2936
                ·
                  refine ⟨2939, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨3001, by norm_num, by omega, by omega⟩
              ·
                by_cases h43 : m ≤ 3064
                ·
                  refine ⟨3067, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨3137, by norm_num, by omega, by omega⟩
            ·
              by_cases h44 : m ≤ 3268
              ·
                by_cases h45 : m ≤ 3206
                ·
                  refine ⟨3209, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨3271, by norm_num, by omega, by omega⟩
              ·
                by_cases h46 : m ≤ 3344
                ·
                  refine ⟨3347, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨3413, by norm_num, by omega, by omega⟩
        ·
          by_cases h47 : m ≤ 4054
          ·
            by_cases h48 : m ≤ 3724
            ·
              by_cases h49 : m ≤ 3568
              ·
                by_cases h50 : m ≤ 3488
                ·
                  refine ⟨3491, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨3571, by norm_num, by omega, by omega⟩
              ·
                by_cases h51 : m ≤ 3640
                ·
                  refine ⟨3643, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨3727, by norm_num, by omega, by omega⟩
            ·
              by_cases h52 : m ≤ 3886
              ·
                by_cases h53 : m ≤ 3800
                ·
                  refine ⟨3803, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨3889, by norm_num, by omega, by omega⟩
              ·
                by_cases h54 : m ≤ 3964
                ·
                  refine ⟨3967, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨4057, by norm_num, by omega, by omega⟩
          ·
            by_cases h55 : m ≤ 4448
            ·
              by_cases h56 : m ≤ 4250
              ·
                by_cases h57 : m ≤ 4150
                ·
                  refine ⟨4153, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨4253, by norm_num, by omega, by omega⟩
              ·
                by_cases h58 : m ≤ 4346
                ·
                  refine ⟨4349, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨4451, by norm_num, by omega, by omega⟩
            ·
              by_cases h59 : m ≤ 4654
              ·
                by_cases h60 : m ≤ 4546
                ·
                  refine ⟨4549, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨4657, by norm_num, by omega, by omega⟩
              ·
                by_cases h61 : m ≤ 4756
                ·
                  refine ⟨4759, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨4871, by norm_num, by omega, by omega⟩
    ·
      by_cases h62 : m ≤ 9970
      ·
        by_cases h63 : m ≤ 6896
        ·
          by_cases h64 : m ≤ 5714
          ·
            by_cases h65 : m ≤ 5224
            ·
              by_cases h66 : m ≤ 4984
              ·
                refine ⟨4987, by norm_num, by omega, by omega⟩
              ·
                by_cases h67 : m ≤ 5104
                ·
                  refine ⟨5107, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨5227, by norm_num, by omega, by omega⟩
            ·
              by_cases h68 : m ≤ 5476
              ·
                by_cases h69 : m ≤ 5348
                ·
                  refine ⟨5351, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨5479, by norm_num, by omega, by omega⟩
              ·
                by_cases h70 : m ≤ 5588
                ·
                  refine ⟨5591, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨5717, by norm_num, by omega, by omega⟩
          ·
            by_cases h71 : m ≤ 6274
            ·
              by_cases h72 : m ≤ 5984
              ·
                by_cases h73 : m ≤ 5848
                ·
                  refine ⟨5851, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨5987, by norm_num, by omega, by omega⟩
              ·
                by_cases h74 : m ≤ 6128
                ·
                  refine ⟨6131, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨6277, by norm_num, by omega, by omega⟩
            ·
              by_cases h75 : m ≤ 6578
              ·
                by_cases h76 : m ≤ 6424
                ·
                  refine ⟨6427, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨6581, by norm_num, by omega, by omega⟩
              ·
                by_cases h77 : m ≤ 6734
                ·
                  refine ⟨6737, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨6899, by norm_num, by omega, by omega⟩
        ·
          by_cases h78 : m ≤ 8308
          ·
            by_cases h79 : m ≤ 7558
            ·
              by_cases h80 : m ≤ 7216
              ·
                by_cases h81 : m ≤ 7054
                ·
                  refine ⟨7057, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨7219, by norm_num, by omega, by omega⟩
              ·
                by_cases h82 : m ≤ 7390
                ·
                  refine ⟨7393, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨7561, by norm_num, by omega, by omega⟩
            ·
              by_cases h83 : m ≤ 7924
              ·
                by_cases h84 : m ≤ 7738
                ·
                  refine ⟨7741, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨7927, by norm_num, by omega, by omega⟩
              ·
                by_cases h85 : m ≤ 8114
                ·
                  refine ⟨8117, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨8311, by norm_num, by omega, by omega⟩
          ·
            by_cases h86 : m ≤ 9100
            ·
              by_cases h87 : m ≤ 8704
              ·
                by_cases h88 : m ≤ 8498
                ·
                  refine ⟨8501, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨8707, by norm_num, by omega, by omega⟩
              ·
                by_cases h89 : m ≤ 8890
                ·
                  refine ⟨8893, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨9103, by norm_num, by omega, by omega⟩
            ·
              by_cases h90 : m ≤ 9544
              ·
                by_cases h91 : m ≤ 9320
                ·
                  refine ⟨9323, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨9547, by norm_num, by omega, by omega⟩
              ·
                by_cases h92 : m ≤ 9766
                ·
                  refine ⟨9769, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨9973, by norm_num, by omega, by omega⟩
      ·
        by_cases h93 : m ≤ 14104
        ·
          by_cases h94 : m ≤ 11740
          ·
            by_cases h95 : m ≤ 10706
            ·
              by_cases h96 : m ≤ 10208
              ·
                refine ⟨10211, by norm_num, by omega, by omega⟩
              ·
                by_cases h97 : m ≤ 10454
                ·
                  refine ⟨10457, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨10709, by norm_num, by omega, by omega⟩
            ·
              by_cases h98 : m ≤ 11210
              ·
                by_cases h99 : m ≤ 10954
                ·
                  refine ⟨10957, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨11213, by norm_num, by omega, by omega⟩
              ·
                by_cases h100 : m ≤ 11480
                ·
                  refine ⟨11483, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨11743, by norm_num, by omega, by omega⟩
          ·
            by_cases h101 : m ≤ 12890
            ·
              by_cases h102 : m ≤ 12298
              ·
                by_cases h103 : m ≤ 12008
                ·
                  refine ⟨12011, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨12301, by norm_num, by omega, by omega⟩
              ·
                by_cases h104 : m ≤ 12586
                ·
                  refine ⟨12589, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨12893, by norm_num, by omega, by omega⟩
            ·
              by_cases h105 : m ≤ 13496
              ·
                by_cases h106 : m ≤ 13184
                ·
                  refine ⟨13187, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨13499, by norm_num, by omega, by omega⟩
              ·
                by_cases h107 : m ≤ 13804
                ·
                  refine ⟨13807, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨14107, by norm_num, by omega, by omega⟩
        ·
          by_cases h108 : m ≤ 17050
          ·
            by_cases h109 : m ≤ 15508
            ·
              by_cases h110 : m ≤ 14794
              ·
                by_cases h111 : m ≤ 14446
                ·
                  refine ⟨14449, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨14797, by norm_num, by omega, by omega⟩
              ·
                by_cases h112 : m ≤ 15146
                ·
                  refine ⟨15149, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨15511, by norm_num, by omega, by omega⟩
            ·
              by_cases h113 : m ≤ 16270
              ·
                by_cases h114 : m ≤ 15884
                ·
                  refine ⟨15887, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨16273, by norm_num, by omega, by omega⟩
              ·
                by_cases h115 : m ≤ 16658
                ·
                  refine ⟨16661, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨17053, by norm_num, by omega, by omega⟩
          ·
            by_cases h116 : m ≤ 18754
            ·
              by_cases h117 : m ≤ 17888
              ·
                by_cases h118 : m ≤ 17464
                ·
                  refine ⟨17467, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨17891, by norm_num, by omega, by omega⟩
              ·
                by_cases h119 : m ≤ 18310
                ·
                  refine ⟨18313, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨18757, by norm_num, by omega, by omega⟩
            ·
              by_cases h120 : m ≤ 19658
              ·
                by_cases h121 : m ≤ 19210
                ·
                  refine ⟨19213, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨19661, by norm_num, by omega, by omega⟩
              ·
                by_cases h122 : m ≤ 20126
                ·
                  refine ⟨20129, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨20611, by norm_num, by omega, by omega⟩
  ·
    by_cases h123 : m ≤ 90644
    ·
      by_cases h124 : m ≤ 43148
      ·
        by_cases h125 : m ≤ 29450
        ·
          by_cases h126 : m ≤ 24334
          ·
            by_cases h127 : m ≤ 22130
            ·
              by_cases h128 : m ≤ 21104
              ·
                refine ⟨21107, by norm_num, by omega, by omega⟩
              ·
                by_cases h129 : m ≤ 21614
                ·
                  refine ⟨21617, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨22133, by norm_num, by omega, by omega⟩
            ·
              by_cases h130 : m ≤ 23206
              ·
                by_cases h131 : m ≤ 22666
                ·
                  refine ⟨22669, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨23209, by norm_num, by omega, by omega⟩
              ·
                by_cases h132 : m ≤ 23770
                ·
                  refine ⟨23773, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨24337, by norm_num, by omega, by omega⟩
          ·
            by_cases h133 : m ≤ 26774
            ·
              by_cases h134 : m ≤ 25520
              ·
                by_cases h135 : m ≤ 24920
                ·
                  refine ⟨24923, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨25523, by norm_num, by omega, by omega⟩
              ·
                by_cases h136 : m ≤ 26138
                ·
                  refine ⟨26141, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨26777, by norm_num, by omega, by omega⟩
            ·
              by_cases h137 : m ≤ 28084
              ·
                by_cases h138 : m ≤ 27424
                ·
                  refine ⟨27427, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨28087, by norm_num, by omega, by omega⟩
              ·
                by_cases h139 : m ≤ 28756
                ·
                  refine ⟨28759, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨29453, by norm_num, by omega, by omega⟩
        ·
          by_cases h140 : m ≤ 35614
          ·
            by_cases h141 : m ≤ 32410
            ·
              by_cases h142 : m ≤ 30890
              ·
                by_cases h143 : m ≤ 30166
                ·
                  refine ⟨30169, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨30893, by norm_num, by omega, by omega⟩
              ·
                by_cases h144 : m ≤ 31640
                ·
                  refine ⟨31643, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨32413, by norm_num, by omega, by omega⟩
            ·
              by_cases h145 : m ≤ 33994
              ·
                by_cases h146 : m ≤ 33196
                ·
                  refine ⟨33199, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨33997, by norm_num, by omega, by omega⟩
              ·
                by_cases h147 : m ≤ 34816
                ·
                  refine ⟨34819, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨35617, by norm_num, by omega, by omega⟩
          ·
            by_cases h148 : m ≤ 39196
            ·
              by_cases h149 : m ≤ 37360
              ·
                by_cases h150 : m ≤ 36476
                ·
                  refine ⟨36479, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨37363, by norm_num, by omega, by omega⟩
              ·
                by_cases h151 : m ≤ 38270
                ·
                  refine ⟨38273, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨39199, by norm_num, by omega, by omega⟩
            ·
              by_cases h152 : m ≤ 41128
              ·
                by_cases h153 : m ≤ 40150
                ·
                  refine ⟨40153, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨41131, by norm_num, by omega, by omega⟩
              ·
                by_cases h154 : m ≤ 42128
                ·
                  refine ⟨42131, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨43151, by norm_num, by omega, by omega⟩
      ·
        by_cases h155 : m ≤ 61778
        ·
          by_cases h156 : m ≤ 50998
          ·
            by_cases h157 : m ≤ 46348
            ·
              by_cases h158 : m ≤ 44198
              ·
                refine ⟨44201, by norm_num, by omega, by omega⟩
              ·
                by_cases h159 : m ≤ 45260
                ·
                  refine ⟨45263, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨46351, by norm_num, by omega, by omega⟩
            ·
              by_cases h160 : m ≤ 48608
              ·
                by_cases h161 : m ≤ 47456
                ·
                  refine ⟨47459, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨48611, by norm_num, by omega, by omega⟩
              ·
                by_cases h162 : m ≤ 49786
                ·
                  refine ⟨49789, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨51001, by norm_num, by omega, by omega⟩
          ·
            by_cases h163 : m ≤ 56128
            ·
              by_cases h164 : m ≤ 53504
              ·
                by_cases h165 : m ≤ 52234
                ·
                  refine ⟨52237, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨53507, by norm_num, by omega, by omega⟩
              ·
                by_cases h166 : m ≤ 54796
                ·
                  refine ⟨54799, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨56131, by norm_num, by omega, by omega⟩
            ·
              by_cases h167 : m ≤ 58886
              ·
                by_cases h168 : m ≤ 57490
                ·
                  refine ⟨57493, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨58889, by norm_num, by omega, by omega⟩
              ·
                by_cases h169 : m ≤ 60314
                ·
                  refine ⟨60317, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨61781, by norm_num, by omega, by omega⟩
        ·
          by_cases h170 : m ≤ 74818
          ·
            by_cases h171 : m ≤ 67990
            ·
              by_cases h172 : m ≤ 64814
              ·
                by_cases h173 : m ≤ 63278
                ·
                  refine ⟨63281, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨64817, by norm_num, by omega, by omega⟩
              ·
                by_cases h174 : m ≤ 66380
                ·
                  refine ⟨66383, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨67993, by norm_num, by omega, by omega⟩
            ·
              by_cases h175 : m ≤ 71314
              ·
                by_cases h176 : m ≤ 69620
                ·
                  refine ⟨69623, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨71317, by norm_num, by omega, by omega⟩
              ·
                by_cases h177 : m ≤ 73040
                ·
                  refine ⟨73043, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨74821, by norm_num, by omega, by omega⟩
          ·
            by_cases h178 : m ≤ 82358
            ·
              by_cases h179 : m ≤ 78494
              ·
                by_cases h180 : m ≤ 76628
                ·
                  refine ⟨76631, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨78497, by norm_num, by omega, by omega⟩
              ·
                by_cases h181 : m ≤ 80404
                ·
                  refine ⟨80407, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨82361, by norm_num, by omega, by omega⟩
            ·
              by_cases h182 : m ≤ 86396
              ·
                by_cases h183 : m ≤ 84346
                ·
                  refine ⟨84349, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨86399, by norm_num, by omega, by omega⟩
              ·
                by_cases h184 : m ≤ 88496
                ·
                  refine ⟨88499, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨90647, by norm_num, by omega, by omega⟩
    ·
      by_cases h185 : m ≤ 190840
      ·
        by_cases h186 : m ≤ 129934
        ·
          by_cases h187 : m ≤ 107248
          ·
            by_cases h188 : m ≤ 97426
            ·
              by_cases h189 : m ≤ 92846
              ·
                refine ⟨92849, by norm_num, by omega, by omega⟩
              ·
                by_cases h190 : m ≤ 95108
                ·
                  refine ⟨95111, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨97429, by norm_num, by omega, by omega⟩
            ·
              by_cases h191 : m ≤ 102214
              ·
                by_cases h192 : m ≤ 99790
                ·
                  refine ⟨99793, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨102217, by norm_num, by omega, by omega⟩
              ·
                by_cases h193 : m ≤ 104704
                ·
                  refine ⟨104707, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨107251, by norm_num, by omega, by omega⟩
          ·
            by_cases h194 : m ≤ 118054
            ·
              by_cases h195 : m ≤ 112504
              ·
                by_cases h196 : m ≤ 109856
                ·
                  refine ⟨109859, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨112507, by norm_num, by omega, by omega⟩
              ·
                by_cases h197 : m ≤ 115246
                ·
                  refine ⟨115249, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨118057, by norm_num, by omega, by omega⟩
            ·
              by_cases h198 : m ≤ 123860
              ·
                by_cases h199 : m ≤ 120926
                ·
                  refine ⟨120929, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨123863, by norm_num, by omega, by omega⟩
              ·
                by_cases h200 : m ≤ 126856
                ·
                  refine ⟨126859, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨129937, by norm_num, by omega, by omega⟩
        ·
          by_cases h201 : m ≤ 157486
          ·
            by_cases h202 : m ≤ 143060
            ·
              by_cases h203 : m ≤ 136340
              ·
                by_cases h204 : m ≤ 133100
                ·
                  refine ⟨133103, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨136343, by norm_num, by omega, by omega⟩
              ·
                by_cases h205 : m ≤ 139660
                ·
                  refine ⟨139663, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨143063, by norm_num, by omega, by omega⟩
            ·
              by_cases h206 : m ≤ 150104
              ·
                by_cases h207 : m ≤ 146540
                ·
                  refine ⟨146543, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨150107, by norm_num, by omega, by omega⟩
              ·
                by_cases h208 : m ≤ 153760
                ·
                  refine ⟨153763, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨157489, by norm_num, by omega, by omega⟩
          ·
            by_cases h209 : m ≤ 173356
            ·
              by_cases h210 : m ≤ 165244
              ·
                by_cases h211 : m ≤ 161320
                ·
                  refine ⟨161323, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨165247, by norm_num, by omega, by omega⟩
              ·
                by_cases h212 : m ≤ 169256
                ·
                  refine ⟨169259, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨173359, by norm_num, by omega, by omega⟩
            ·
              by_cases h213 : m ≤ 181870
              ·
                by_cases h214 : m ≤ 177550
                ·
                  refine ⟨177553, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨181873, by norm_num, by omega, by omega⟩
              ·
                by_cases h215 : m ≤ 186298
                ·
                  refine ⟨186301, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨190843, by norm_num, by omega, by omega⟩
      ·
        by_cases h216 : m ≤ 273736
        ·
          by_cases h217 : m ≤ 225836
          ·
            by_cases h218 : m ≤ 205130
            ·
              by_cases h219 : m ≤ 195490
              ·
                refine ⟨195493, by norm_num, by omega, by omega⟩
              ·
                by_cases h220 : m ≤ 200254
                ·
                  refine ⟨200257, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨205133, by norm_num, by omega, by omega⟩
            ·
              by_cases h221 : m ≤ 215246
              ·
                by_cases h222 : m ≤ 210128
                ·
                  refine ⟨210131, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨215249, by norm_num, by omega, by omega⟩
              ·
                by_cases h223 : m ≤ 220468
                ·
                  refine ⟨220471, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨225839, by norm_num, by omega, by omega⟩
          ·
            by_cases h224 : m ≤ 248624
            ·
              by_cases h225 : m ≤ 236944
              ·
                by_cases h226 : m ≤ 231328
                ·
                  refine ⟨231331, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨236947, by norm_num, by omega, by omega⟩
              ·
                by_cases h227 : m ≤ 242710
                ·
                  refine ⟨242713, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨248627, by norm_num, by omega, by omega⟩
            ·
              by_cases h228 : m ≤ 260870
              ·
                by_cases h229 : m ≤ 254660
                ·
                  refine ⟨254663, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨260873, by norm_num, by omega, by omega⟩
              ·
                by_cases h230 : m ≤ 267230
                ·
                  refine ⟨267233, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨273739, by norm_num, by omega, by omega⟩
        ·
          by_cases h231 : m ≤ 331840
          ·
            by_cases h232 : m ≤ 301406
            ·
              by_cases h233 : m ≤ 287236
              ·
                by_cases h234 : m ≤ 280408
                ·
                  refine ⟨280411, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨287239, by norm_num, by omega, by omega⟩
              ·
                by_cases h235 : m ≤ 294238
                ·
                  refine ⟨294241, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨301409, by norm_num, by omega, by omega⟩
            ·
              by_cases h236 : m ≤ 316240
              ·
                by_cases h237 : m ≤ 308720
                ·
                  refine ⟨308723, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨316243, by norm_num, by omega, by omega⟩
              ·
                by_cases h238 : m ≤ 323948
                ·
                  refine ⟨323951, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨331843, by norm_num, by omega, by omega⟩
          ·
            by_cases h239 : m ≤ 365354
            ·
              by_cases h240 : m ≤ 348188
              ·
                by_cases h241 : m ≤ 339904
                ·
                  refine ⟨339907, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨348191, by norm_num, by omega, by omega⟩
              ·
                by_cases h242 : m ≤ 356660
                ·
                  refine ⟨356663, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨365357, by norm_num, by omega, by omega⟩
            ·
              by_cases h243 : m ≤ 383344
              ·
                by_cases h244 : m ≤ 374236
                ·
                  refine ⟨374239, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨383347, by norm_num, by omega, by omega⟩
              ·
                by_cases h245 : m ≤ 392666
                ·
                  refine ⟨392669, by norm_num, by omega, by omega⟩
                ·
                  refine ⟨402239, by norm_num, by omega, by omega⟩

#print axioms finite_interval_certificate
