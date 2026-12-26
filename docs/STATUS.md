# 現在の状態

2026-12-27 / v1.0.0

## A-v66 の形式化は進行中

[原稿](https://github.com/uedakazushi/poisson-cubic/blob/c427358d0be2792f77c78571b88cea8defbe05c0/papers/poisson-cubic.tex) の定理7・命題15・補題12・系3・例2を対象とする。分類の19課題と新規45課題の計64課題のうち、21課題が証明済み、43課題が未完。新規45課題は原稿39項目を41課題に分け、さらに4補助課題を加えたもの。難易度や既存証明の再利用量が異なるため、件数は作業量の達成率を意味しない。

- `ProjectiveRank` は原稿の直線商の補題。交代な sharp 写像を両側から商とその双対で挟む。像と直線の共通部分の次元の2倍だけ階数が落ちる。[実装](../NcCubic/ProjectiveRank.lean) と [検査する型](../NcCubic/Classical.lean) を照合した。次は `BlockRank` で各ブロックの像と Euler 方向を扱う。
- `Numbers` は [次元式の算術](../NcCubic/FermatDimensions.lean) の補助課題。符号、中心変数の個数、整数の割算、隣接差、狭義減少の範囲を原稿と照合した。成分数定理の三項は全て未完。
- 原稿39項目のうち新規の最終型で照合した証明は直線商の補題1件。分類の実質的成果は以下の範囲。既存部分と重なる項目も、現行版の全結論を照合するまで保留している。未完の各主張は [課題台帳](../blueprint/tasks.json) と [Verso](../blueprint/verso/NcCubicBlueprint/Chapters/Classical.lean) を参照。

## 今回の検証

- Lean 4.35.0 と固定依存を使用。`bash scripts/check.sh --classical-check` は追加3モジュールをビルドし、21定理の宣言、上記二つの最終型、取り込んだ NcCubic の38宣言の推移的公理監査を通過。許容公理は propext、Classical.choice、Quot.sound のみ。型と原稿の照合は AI による点検で、共同研究者の承認や外部査読は推定しない。
- `python3 scripts/check_blueprint.py --source ../poisson-cubic` で入力13件の SHA-256 と39項目の抽出結果を照合。静的な全302モジュールの検査、64課題・93依存辺と Verso の照合に成功。6通りの誤登録を検出した。`bash scripts/check.sh --complete` は未完43課題を検出して非ゼロ終了した。
- 原典の二つの検算スクリプトは有理数上で成功。節点型・尖点型の階数33と指定小行列式、可約 Hessian 例の対称化行列を再現した。Lean での証明は未完。
- 日本語主原稿の LuaLaTeX 組版、3ページの PDF と SyncTeX を確認。追加した Verso 章は単独でコンパイル済み。全ライブラリの再ビルド・旧分類の再監査・Verso 全体の HTML/PDF はこの記録では未確認。以前の検証記録とは区別する。

## 分類の参照版で証明した範囲

`NcCubic.theorem113 : NcCubic.Geometry.GeometricClassificationStatement`
を [Completion.lean](../NcCubic/Completion.lean) で証明した。
滑らかな複素射影三次超曲面上の任意の非零Poisson双ベクトルを対象とし、
ブロック正規形と逆方向をともに結論する。表示・同型・持上げ・比較を追加仮定にしない。
最終型と実際の証明依存は、原論文に対する独立レビューを通過した。

### 分類の内訳

19課題（P0–P5・P6a・P6b・L0–L5・A・G0–G2・T）すべてが完了した。

- 多項式・Lie理論：gradientのKoszul完全性、JacobiとHessian互換性、
  基点自由な形式族からの非退化形式、supportの半単純Lie分解、元のtrivectorの正規化、
  三次式のブロック分解、逆方向のJacobiを証明した。
- アフィン分類：`theorem113_affine : AffineClassificationStatement`。
  Bertiniの代わりに最大階数・行列式pencilを使う。gradientの大域正則列そのものを主張せず、
  局所Cohen–Macaulay性とKoszulの局所大域接続を使う。
- G0：実際のEuler列・twistのコホモロジー消滅からambientへ持ち上げ、
  元のEuler商の大域切断上の全射性から二次切断を得る。
  全開集合上の括弧比較と法線方向の消滅、Euler補正・高次Koszul完全性から定数trivectorを得る。
  `exists_standardRepresentative` は任意の双ベクトルの標準表示の存在を証明する。
- G0の線形同型：`hypersurfaceBivectorEquiv` と
  `hypersurfaceExteriorBivectorEquiv` を構成した。後者の始域は元の外積三乗であり、
  終域は実際の大域双ベクトル切断をその複素係数作用で見た加群である。
  順写像・逆写像の標準表示と全開集合上の括弧の式を証明した。
- G1：超曲面の全開集合上のJacobiからEuler∧Jacobiatorの係数可除性を導き、
  斉次商・divergence・Euler恒等式・定数syzygy消滅から全多項式Jacobiを得る。
  実際の標準括弧について両方向の同値を証明した。
- G2：scheme smoothnessと孤立gradient条件を比較し、次数0チャート環・局所化・超曲面商環の
  括弧を全構造層へ降下した。標準外積双対射の行列式公式と同型性、
  実際の双ベクトルと誘導括弧の相互回収・単射性を証明した。
- T：任意の切断を標準表示し、Jacobi比較からアフィン分類へ適用する。
  逆方向では標準同型を使い、正規形から実際の非零Poisson双ベクトルを構成する。

site側とnative側の直和・外積の比較は、一般のschemeで証明した標準同型を使う。
構造射の表記を変える移送は実際の射の等式による線形移送であり、全開集合上の括弧を保存する。
未証明の表示や比較を隠したtypeclass・oracleは使わない。

### 参照版との対応

対象は代数的なscheme上の接層外積の大域切断で、Poisson条件は標準的な誘導双導分の
全開集合上のJacobi恒等式で定義する。これは標数0でSchouten自己括弧の消滅と同値になる
通常の定義選択であり、原定理の代数的な分類対象は変更しない。
別個のSchouten演算やその同値定理、解析的切断・GAGA比較のLean実装は主張しない。
量子化・一般階数・退化スキーム・moduliも定理第3項の完成範囲に含めない。

### 参照版の検証記録

2026-11-13 の記録では全体ビルド、分類の完成判定、299モジュール・3242宣言の公理監査・127課題宣言の検査、Stacks アダプター2宣言の監査、19ノードの Verso HTML と PDF の生成に成功した。現在の分類判定は `bash scripts/check.sh --normal-form`。再現手順は [README](../README.md)、TeX 環境の補足は [TEX_RUNTIME](TEX_RUNTIME.md) を参照。
