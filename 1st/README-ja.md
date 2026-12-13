[English](README.md) | [Japanese](README-ja.md)

# Z₂ の証明論的順序数と BM4 の順序型が等しいことの解説

このリポジトリは、[apgoucher/z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4) の証明の数学を解説する。上流は形式的な証明である。ここでは形式化には触れず、定義、定理、証明（または証明の概略）を数式で書く。解説は上流のコミット [fd800ec](https://github.com/apgoucher/z2_eq_bm4/tree/fd800eccc0d345f9d23dddbe86781d92c0de86b0) に基づく。

各章には日本語版（[ja/](ja/)）と英語版（[en/](en/)）がある。

## 章

| 章 | 内容 |
|---|---|
| [1. BM4](ja/01-bm4.md) | 配列、親と先祖、展開、種、BM4 の関係 |
| [2. Z₂](ja/02-z2.md) | 言語、公理、導出、モデル、最小原理、提示、$`\Vert \mathrm{Z}_2\Vert`$ |
| [3. BM4 の整列性](ja/03-bm4-wo.md) | 写しの間の先祖、ラベルの枠、有限反映原理、展開定理、順序数のラベル、BM4 の順序数 |
| [4. 主定理と証明の形](ja/04-main.md) | 主定理、2 つの不等式、背の高い種の下にあること |
| [5. BM4 の下界 1：導出をプログラムに変える](ja/05-bm4-lower-calculus.md) | 型と行、プログラムと値、コンパイル、挑戦者 |
| [6. BM4 の下界 2：機械と BM4 の降下](ja/06-bm4-lower-machine.md) | 世界とヒープ、呼び出しの幾何、1 歩の降下、順位と埋め込み |
| [7. BM4 の上界 1：配列の番号付けと詰め物つきの順序](ja/07-bm4-upper-order.md) | 配列の番号、活きた番号、順序 $`\sqsubset_h`$ |
| [8. BM4 の上界 2：Z₂ のモデルの中の反映](ja/08-bm4-upper-models.md) | 図表、行の関係、閉じた切断、名前と包、最初の欠落、種と最初の表現 |
| [9. BM4 の上界 3：証明書と検査器](ja/09-bm4-upper-certificate.md) | ラベル、依頼、規則、受理、ℕ での存在 |
| [10. BM4 の上界 4：モデルの中の健全性と最小元の原理](ja/10-bm4-upper-soundness.md) | ラベルの値、上界の移動、提示 $`\varphi_h`$、最小元の原理 |
| [11. BM4 の上界 5：完全性と組み立て](ja/11-bm4-upper-assembly.md) | Henkin の完全性定理、BM4 の上界の組み立て、まとめ |

## 関連する資料

- [‖PA‖ ≤ ‖PrSS‖ の証明](../misc/pa-leq-prss/README-ja.md)：BM4 の下界の証明の方法（第 5 章、第 6 章）を、小さい組で述べる。Z₂ の代わりにペアノ算術 PA を、BM4 の代わりに原始数列システム PrSS を使う。1 歩ごとの降下は、BM4 の配列の代わりに順序数の評価で示す。

## 主定理

```math
\|\mathrm{Z}_2\| = \|\mathrm{BM4}\|
```

- 左辺は二階算術 Z₂ の証明論的順序数である。算術的な論理式で与えた $`\mathbb N`$ 上の計算可能な全順序のうち、Z₂ が最小原理を証明できるものの順序型の上限である（第 2 章）。
- 右辺は、バシク行列システム第 4 版（BM4）の生成された配列の上に、展開で定まる関係の順序型である。配列と関係は第 1 章で定める。関係が整列順序であることは第 3 章で示す。順序型も第 3 章で定める。

## 証明の形

証明は 2 つの不等式からなる（第 4 章）。「BM4 の下界」は不等式 $`\|\mathrm{Z}_2\| \le \|\mathrm{BM4}\|`$ を指す。この不等式は $`\|\mathrm{BM4}\|`$ を下から押さえる。「BM4 の上界」は不等式 $`\|\mathrm{BM4}\| \le \|\mathrm{Z}_2\|`$ を指す。この不等式は $`\|\mathrm{BM4}\|`$ を上から押さえる。

- **BM4 の下界** $`\|\mathrm{Z}_2\| \le \|\mathrm{BM4}\|`$（第 5 章、第 6 章）。最小原理の導出を、継続渡しの形のプログラムに変える。プログラムを、降下列を主張する挑戦者とつなぎ、機械で実行する。機械の状態は BM4 の配列を持ち、1 歩ごとに配列が真に減る。最初の配列は、導出と論理式だけで決まる種 $`E_{V+3}`$ より下にある。
- **BM4 の上界** $`\|\mathrm{BM4}\| \le \|\mathrm{Z}_2\|`$（第 7 章から第 11 章）。外から固定した高さ $`h`$ ごとに、種 $`E_h`$ より下の BM4 を含む提示 $`\varphi_h`$ を作る。$`\mathrm{Min}(\varphi_h)`$ が Z₂ のすべてのモデルで真であることを示し、完全性定理で導出を得る。そのために次の 3 つを示す。
  1. Z₂ の各モデルの中に、種の表現がある（第 8 章）。
  2. 展開の 1 歩ごとに、有限の証明書がある（第 9 章）。
  3. 証明書の検査器は、各モデルの中で健全である（第 10 章）。

どちらの方向も、BM4 の整列性（第 3 章）を使う。整列性は Hunter の方法で、メタ理論の順序数を使って示す。

## 読み方

- 第 1 章から第 4 章は、残りのすべての章の前提である。
- BM4 の下界だけを読むなら、第 1 章から第 6 章を読む。
- BM4 の上界だけを読むなら、第 1 章から第 4 章と第 7 章から第 11 章を読む。
- 各章の先頭の「前提」の表は、その章が使う前の章の言葉を挙げる。各章の最後の「このリポジトリでの使われ方」の表は、その章の結果を使う章を挙げる。

数式は GitHub で表示できる形（`` $`…`$ `` と ```` ```math ````）で書いてある。

## 参考文献

- apgoucher, *The proof-theoretic ordinal of Z₂ and the Bashicu matrix system*, https://github.com/apgoucher/z2_eq_bm4 （解説の対象）
- Rachel Hunter, *Well-Orderedness of the Bashicu Matrix System*, arXiv:2307.04606, https://arxiv.org/abs/2307.04606 （第 3 章の方法）
- EgoFakeFantasy ほか, *BMS-Well-Ordering-Lean*, https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean （BM4 の定義と展開の組合せ論。上流が一部を取り入れている）
- Googology Wiki, *Bashicu matrix system*, https://googology.fandom.com/wiki/Bashicu_matrix_system （BMS とその版。BMS は Bashicu が考案した）
- Stephen G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Cambridge University Press, 2009 （二階算術）

## ライセンス

[Apache License 2.0](../LICENSE)。上流の [apgoucher/z2_eq_bm4](https://github.com/apgoucher/z2_eq_bm4) が含むライセンスと同じものである。
