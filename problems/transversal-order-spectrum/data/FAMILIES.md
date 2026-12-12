# High-order code families

Each row describes one connected component up to local unitaries and permutations. Its code spaces form a torus of the given dimension. The type number links to a normalized representative with the first word moved to zero. The table uses the original canonical angles and residues.

For a row with order $m$ and angles $a$, form the binary words with $a\cdot x\equiv r\pmod m$ and their complements at residue $s$. Bit 0 of each mask corresponds to the first angle. The weights and signed phase graph are in [extremes.json](extremes.json). See [Sections 6–9](../output/pdf/paper.pdf#page=7) for the construction, equivalence relation and squared signature.

## 7 qubits

| Type | Order | Angles | $r,s$ | Dimension | Squared signature |
| --- | ---: | --- | --- | ---: | ---: |
| [01](../Transversal/High.lean#L11) | 17 | 1, 1, 2, 4, 4, 6, 7 | 0, 8 | 1 | 831/289 |
| [02](../Transversal/High.lean#L18) | 17 | 1, 1, 2, 4, 4, 6, 8 | 1, 8 | 1 | 681/289 |
| [03](../Transversal/High.lean#L25) | 18 | 1, 2, 3, 4, 5, 6, 8 | 0, 11 | 1 | 161/81 |

## 8 qubits

| Type | Order | Angles | $r,s$ | Dimension | Squared signature |
| --- | ---: | --- | --- | ---: | ---: |
| [04](../Transversal/High.lean#L32) | 37 | 1, 2, 4, 7, 9, 10, 12, 15 | 1, 22 | 4 | 3508/1369 |
| [05](../Transversal/High.lean#L39) | 37 | 1, 2, 4, 7, 9, 10, 15, 16 | 1, 26 | 4 | 3292/1369 |
| [06](../Transversal/High.lean#L46) | 37 | 1, 2, 4, 7, 9, 12, 15, 16 | 1, 28 | 5 | 2876/1369 |
| [07](../Transversal/High.lean#L53) | 38 | 1, 2, 3, 4, 10, 10, 15, 16 | 3, 20 | 5 | 980/361 |
| [08](../Transversal/High.lean#L60) | 38 | 1, 2, 3, 4, 10, 10, 16, 17 | 5, 20 | 5 | 636/361 |
| [09](../Transversal/High.lean#L67) | 38 | 1, 2, 4, 7, 9, 10, 12, 16 | 0, 23 | 6 | 956/361 |
| [10](../Transversal/High.lean#L74) | 38 | 1, 2, 4, 9, 10, 12, 15, 16 | 0, 31 | 5 | 880/361 |
| [11](../Transversal/High.lean#L81) | 38 | 1, 2, 4, 10, 10, 15, 16, 17 | 17, 20 | 5 | 910/361 |
| [12](../Transversal/High.lean#L88) | 38 | 1, 2, 5, 6, 8, 10, 14, 17 | 0, 25 | 5 | 664/361 |
| [13](../Transversal/High.lean#L95) | 38 | 1, 2, 6, 7, 10, 12, 15, 18 | 8, 25 | 4 | 628/361 |
| [14](../Transversal/High.lean#L102) | 38 | 1, 2, 6, 7, 10, 13, 16, 18 | 9, 26 | 5 | 740/361 |
| [15](../Transversal/High.lean#L109) | 38 | 1, 2, 6, 8, 10, 13, 14, 17 | 0, 33 | 6 | 1044/361 |
| [16](../Transversal/High.lean#L116) | 38 | 1, 2, 6, 10, 12, 15, 17, 18 | 18, 25 | 6 | 768/361 |
| [17](../Transversal/High.lean#L123) | 38 | 1, 2, 6, 10, 13, 16, 17, 18 | 19, 26 | 4 | 1120/361 |
| [18](../Transversal/High.lean#L130) | 38 | 1, 2, 8, 11, 14, 14, 17, 18 | 19, 28 | 3 | 1098/361 |
| [19](../Transversal/High.lean#L137) | 38 | 1, 3, 4, 7, 10, 12, 16, 18 | 0, 33 | 6 | 1208/361 |
| [20](../Transversal/High.lean#L144) | 38 | 1, 3, 4, 8, 9, 10, 14, 16 | 0, 27 | 5 | 936/361 |
| [21](../Transversal/High.lean#L151) | 39 | 1, 2, 5, 6, 11, 14, 15, 18 | 1, 32 | 6 | 3764/1521 |
| [22](../Transversal/High.lean#L158) | 40 | 1, 2, 5, 6, 8, 14, 15, 18 | 0, 29 | 6 | 299/100 |
| [23](../Transversal/High.lean#L165) | 40 | 1, 2, 6, 7, 10, 13, 16, 18 | 7, 26 | 6 | 261/100 |
| [24](../Transversal/High.lean#L172) | 40 | 1, 2, 6, 7, 10, 16, 18, 19 | 13, 26 | 6 | 209/100 |
| [25](../Transversal/High.lean#L179) | 40 | 1, 3, 4, 8, 10, 12, 14, 19 | 4, 27 | 6 | 133/100 |
| [26](../Transversal/High.lean#L186) | 40 | 1, 4, 5, 6, 8, 12, 15, 18 | 5, 24 | 5 | 101/50 |
| [27](../Transversal/High.lean#L193) | 42 | 1, 3, 4, 8, 10, 15, 18, 20 | 4, 33 | 7 | 20/9 |

## 9 qubits

| Type | Order | Angles | $r,s$ | Dimension | Squared signature |
| --- | ---: | --- | --- | ---: | ---: |
| [28](../Transversal/High.lean#L200) | 100 | 1, 3, 12, 16, 26, 30, 34, 38, 45 | 29, 76 | 9 | 9/5 |
| [29](../Transversal/High.lean#L207) | 100 | 1, 4, 7, 12, 16, 22, 32, 38, 49 | 20, 61 | 9 | 1389/625 |
| [30](../Transversal/High.lean#L214) | 100 | 1, 4, 10, 13, 18, 24, 30, 42, 49 | 14, 77 | 8 | 197/100 |
| [31](../Transversal/High.lean#L221) | 100 | 1, 4, 10, 15, 22, 28, 42, 46, 49 | 42, 75 | 9 | 12/5 |
| [32](../Transversal/High.lean#L228) | 100 | 1, 4, 10, 18, 23, 27, 30, 38, 44 | 23, 72 | 9 | 873/500 |
| [33](../Transversal/High.lean#L235) | 100 | 1, 4, 10, 18, 23, 30, 38, 44, 49 | 45, 72 | 8 | 1201/500 |
| [34](../Transversal/High.lean#L242) | 101 | 1, 3, 8, 10, 21, 26, 30, 35, 47 | 11, 69 | 8 | 21492/10201 |
| [35](../Transversal/High.lean#L249) | 101 | 1, 3, 8, 10, 21, 26, 35, 43, 47 | 11, 82 | 9 | 18780/10201 |
| [36](../Transversal/High.lean#L256) | 102 | 1, 4, 6, 16, 19, 29, 30, 40, 50 | 23, 70 | 9 | 1601/867 |
| [37](../Transversal/High.lean#L263) | 102 | 1, 4, 6, 16, 29, 30, 40, 47, 50 | 51, 70 | 9 | 1484/867 |
| [38](../Transversal/High.lean#L270) | 102 | 1, 4, 10, 18, 24, 31, 38, 43, 50 | 1, 14 | 8 | 1861/867 |
| [39](../Transversal/High.lean#L277) | 102 | 1, 6, 9, 14, 22, 26, 39, 42, 46 | 15, 88 | 9 | 4807/2601 |
| [40](../Transversal/High.lean#L284) | 102 | 1, 6, 14, 17, 26, 30, 37, 40, 50 | 32, 87 | 8 | 6980/2601 |
| [41](../Transversal/High.lean#L291) | 102 | 1, 6, 14, 17, 26, 30, 40, 47, 50 | 32, 97 | 9 | 1333/867 |
| [42](../Transversal/High.lean#L298) | 102 | 1, 7, 17, 20, 24, 32, 36, 40, 50 | 57, 68 | 9 | 5159/2601 |
| [43](../Transversal/High.lean#L305) | 102 | 1, 9, 12, 16, 22, 27, 30, 46, 50 | 22, 89 | 9 | 467/289 |
| [44](../Transversal/High.lean#L312) | 102 | 2, 3, 12, 17, 20, 28, 30, 38, 39 | 17, 70 | 9 | 1225/867 |
| [45](../Transversal/High.lean#L319) | 104 | 1, 4, 10, 16, 23, 29, 34, 44, 48 | 27, 78 | 9 | 1229/676 |
| [46](../Transversal/High.lean#L326) | 104 | 1, 4, 10, 16, 23, 34, 44, 48, 51 | 49, 78 | 9 | 1581/676 |
| [47](../Transversal/High.lean#L333) | 105 | 1, 3, 8, 10, 22, 27, 36, 45, 49 | 11, 85 | 9 | 5972/3675 |
| [48](../Transversal/High.lean#L340) | 105 | 1, 3, 8, 10, 27, 31, 36, 45, 49 | 11, 94 | 8 | 11668/3675 |
| [49](../Transversal/High.lean#L347) | 105 | 1, 3, 10, 22, 27, 31, 36, 45, 49 | 3, 11 | 9 | 3884/2205 |
| [50](../Transversal/High.lean#L354) | 105 | 1, 6, 7, 10, 24, 27, 29, 32, 45 | 7, 69 | 9 | 31036/11025 |
| [51](../Transversal/High.lean#L361) | 105 | 1, 6, 9, 14, 23, 27, 30, 40, 47 | 15, 77 | 9 | 21916/11025 |
| [52](../Transversal/High.lean#L368) | 105 | 1, 6, 9, 14, 27, 30, 40, 43, 47 | 15, 97 | 8 | 31516/11025 |
| [53](../Transversal/High.lean#L375) | 105 | 1, 7, 12, 16, 19, 27, 30, 36, 40 | 0, 83 | 9 | 6788/3675 |
| [54](../Transversal/High.lean#L382) | 108 | 1, 4, 10, 13, 18, 24, 34, 46, 53 | 14, 81 | 9 | 1399/972 |
| [55](../Transversal/High.lean#L389) | 110 | 1, 4, 10, 13, 18, 24, 35, 42, 54 | 14, 77 | 9 | 1108/605 |
| [56](../Transversal/High.lean#L396) | 110 | 1, 4, 10, 18, 24, 35, 42, 47, 54 | 1, 14 | 9 | 441/275 |
| [57](../Transversal/High.lean#L403) | 110 | 1, 16, 19, 25, 28, 36, 40, 48, 52 | 19, 26 | 9 | 1107/605 |
