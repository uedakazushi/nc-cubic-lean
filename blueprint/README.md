# poisson-cubic 古典論の Blueprint

2026-12-27 / v1.36.0

[固定した原典](../paper/poisson-cubic.json) は `poisson-cubic` A-v66。
本文と付録の定理7、命題15、補題12、系3、例2の計39環境を対象とする。
一つの環境に複数の結論がある場合はすべてを追跡する。[型の照合記録](../docs/TYPE_REVIEW.md) は原典の行、Lean の命題と証明を項目ごとに示す。
`thm:pg-normal` と `pthm:normal-form` は同じ定理のラベルである。
原典の環境数、証明を分割した課題数、Lean の宣言数はそれぞれ異なる。

[Verso Blueprint](verso/README.md) では分類を扱う3章で参照版の
[定理1.1(3)](../paper/source.json) を、`Classical.lean` で A-v66 の結果を扱う。
`Casimir` は P2 と G2 を使い、正規形の導出と独立に証明した。
`Represent` は実際の大域切断の線形同型と延長、`Ideal` は射影上のイデアル層を扱う。
`Normal` は正規形・逆構成に共通の結論に一般階数を含める。
`Bondal` は元の超曲面上で [括弧から定義したイデアル層](../NcCubic/PaperBondalPower.lean) を用い、零括弧と全ての許容階数を含む。[正規形との比較](../NcCubic/PaperBondalComparison.lean) は閉部分スキームの同型を周囲の射影空間上で与える。`Support` は全スキーム点についての台とスキームとしての余積の結論を分け、[元の切断に対する等式](../NcCubic/PaperSupportOriginal.lean) を含む。
`Fibres` の微分の全射性から `Log` の [捻った大域切断](../NcCubic/PaperLogSections.lean) が非零となる。引き戻しと可逆な開集合上での対数式も切断として比較した。
重み付き Proj への写像は `Fibres`、優越性と一般の値での解析的な葉の存在は `Integrals`、一般葉の代数的閉包は `Closure` で証明した。任意の非零切断から同一の基底で正規形と二つの第一積分を取り出す定理は [normal_integrals](../NcCubic/PaperFibresNormal.lean) にある。正則葉による飽和後の成分の選択と、特異な残余二次曲面の例も確認した。
`Threefold` は三様体での [零点スキームへの各射](../NcCubic/PaperThreefoldOriginal.lean) と残余の長さまで、`Elliptic` は [元の四様体の切断](../NcCubic/PaperEllipticOriginal.lean) から各退化イデアルを求め、全素点での特異性の判定と体値点での modular 場まで扱う。
残余零点の完全交叉は `ZeroCI`、三次四様体の平面と自己共役行列での判定は `Hessian`、
任意の底変換と相対 Jacobi 零スキームは補助課題 `Family` で証明した。
消失次数を保つ持上げと障害の完全列は `Lifting`、トーラス作用による括弧は `Toric` で証明した。原典の補足のうち、平面制限が零の例、特異スキームの横断長と二曲線での持上げの計算をそれぞれ `Closure`、`Elliptic`、`Obstruction` に収録した。
分離型四様体の二成分で障害が非零になることは `Obstruction`、
滑らかな射影完全交叉上の低次数消滅は `Vanishing` で証明した。
完全交叉における非零双ベクトルと非零 Poisson 構造の存在判定は `CI` で証明した。
`Homogeneous` は軌道写像の微分と有限次元空間上の固有ベクトルから非零の Poisson 構造を与える。固定商では自己同型の群スキームの作用と押し出しの一致を確認した。相対商では代表を選んだ商と射影線形群による商の同値、始点と終点を与える写像の不分岐性、指定点と残余 gerbe に沿う二つの 2-ファイバーを検証した。二つの三次式が変動する場合も [有限主開被覆上の線形化](../NcCubic/PaperRelativeLinear.lean) を証明し、任意の複素代数上で対の矢を括弧を保つ同型と同定した。代表を選んだ対象の間では [商スタックの忘却射](../NcCubic/PaperRelativeSiteForget.lean) とスキーム同型の対応を確認した。商スタックの点の位相と軌道空間の位相は一致し、相対商の成分は一般階数で添字付けられる。商への標準射の自己引戻しと切片におけるエタール性の判定を得た。`RelativeCount` は被覆するエタール切片を構成し、被約な階数層と成分の次元公式を与える。成分数定理は3項全てを証明した。[Fixed](../NcCubic/PaperFixed.lean) は 04TK を適用し、固定商の有限型 DM 性と成分の軌道による表示を与える。体上の対と三次式の自己同型の層を安定化群で表し、忘却射と二つのファイバー積を同じモデル上で比較した。[Relative](../NcCubic/PaperRelative.lean) は 04Y5 による表現可能性を実際の忘却射へ移し、三次式と対の両商の有限型 DM 性、忘却射の有限型アフィン性と二つの引戻しを与える。
成分数定理の三項のうち `FermatScheme` は固定スキーム、`FermatStack` は固定商に対応する。前者は集合分割、後者は整数分割で成分を分類し、零構造の補集合も扱う。補足として集合分割の指数型母関数を形式的冪級数の等式で示し、三次四様体で三つの分類を照合した。比較表全体と N = 9 における固定商の二つの逆像、一般三次での既約性と、相対階数層により定まる成分集合の写像も検証した。
以下の第1–4節の番号参照も分類の参照版に従う。
このREADMEは目標と契約の入口、[tasks.json](tasks.json) は依存関係・受入条件・
状態の正本である。実装先候補は未作成ファイルを含む配置案で、証明済み宣言ではない。

| 本文 | 内容 |
|---|---|
| [多項式・Hessian・Jacobi](verso/NcCubicBlueprint/Chapters/Foundations.lean) | P0–P6b。座標変換、gradient syzygy、符号込みJacobi展開、多項式の分解と逆構成 |
| [対称形式とLie理論](verso/NcCubicBlueprint/Chapters/LieTheory.lean) | L0–L5。最大階数による非退化形式、support、根基・最高根の証拠、三次元分解 |
| [幾何学的な完成](verso/NcCubicBlueprint/Chapters/Completion.lean) | A・G0–G2・T。任意の射影切断の表示、Jacobi持上げ、降下と分類の最終型 |
| [古典論の全体](verso/NcCubicBlueprint/Chapters/Classical.lean) | 一般階数、葉と退化、Bondal 下界、モジュライ、特殊ブロック、付録 |

HTMLはルートで `bash scripts/build_blueprint.sh` を実行し、
`blueprint/verso/_out/site/html-multi/index.html` を開く。
式のある本文、依存グラフ、進捗表、検証済みLean宣言へのリンクを生成する。

## 1. 分類の二段階

\(V\) を複素 \(N\ge5\) 次元ベクトル空間、\(F\in\operatorname{Sym}^3V^*\) を非零とし、
\(X=V(F)\subset\mathbf P(V)\) が滑らかとする。原論文の定理1.1(1)(2)による表示
\(q=\iota_{dF}P\)、\(P\in\Lambda^3V\) を得たとき、非零Poisson構造に対して
\(k\ge1,m\ge0,N=3k+m\) と線形座標 \(x_s=(x_{s1},x_{s2},x_{s3}),u\) が存在し、

\[
P=\sum_{s=1}^k\partial_{x_{s1}}\wedge\partial_{x_{s2}}\wedge\partial_{x_{s3}},
\qquad F=\sum_{s=1}^k f_s(x_s,u).
\]

各 \(f_s\) は全次数3で、同じ中心変数 \(u\) を共有してよい。括弧は
\(\{x_{s1},x_{s2}\}=\partial_{x_{s3}}f_s\) と循環置換で与えられ、ブロック間と中心変数の
括弧は0である。逆にこの表示はPoisson構造を与える。
座標、ブロック順序、中心三次式の配分の一意性は主張しない。

**アフィン目標 A** は、具体的な \(F,P\) と \(q\) のJacobi恒等式からこの表示を得ること。
**幾何学的分類 T** は、任意の \(X\) 上のPoisson sectionに対してAを適用できることも示す。
元の定理には後者が必要である。

## 2. Leanに置いた正確なアフィン契約

`NcCubic/Statement.lean` は次を定義する。

| 記法 | Lean |
|---|---|
| \(V=\mathbf C^N\) | `CoordinateSpace N` |
| \(\mathbf C[z_1,\ldots,z_N]\) | `CubicPolynomial N`（名前は対象用途を示し、次数は別に仮定） |
| \(P\) | `AlternatingMap ℂ (Covector N) ℂ (Fin 3)` |
| \(q^{ij}=\sum_a P^{ija}F_a\) | `contractionCoefficients F P` |
| \(\{f,g\}=\sum_{i,j}q^{ij}f_i g_j\) | `bracketFromCoefficients q f g` |
| 全多項式に対するJacobi | `SatisfiesJacobi` |
| gradientの共通零点が原点のみ | `HasIsolatedGradientZero F` |
| 三次元ブロック＋中心の添字 | `BlockIndex k m := (Fin k × Fin 3) ⊕ Fin m` |
| 可逆な座標変換 | `Module.Basis (BlockIndex k m) ℂ (CoordinateSpace N)` |
| \(F\) の座標変換 | `polynomialInBasis F b` |
| 正規形の存在 | `HasBlockNormalForm F P` |
| アフィン分類の契約 | `AffineClassificationStatement` |

最後の命題は \(N\ge5\)、\(F\ne0\)、三次斉次性、gradient条件、\(P\ne0\) の下で
Jacobiと正規形を同値とする。**`def ... : Prop` を定義したことは証明ではない。**
この命題は `NcCubic.theorem113_affine` で証明済みである。

trivectorの正規形は、任意の3つの共変ベクトル \(\alpha_i\) に対して
\[
P(\alpha_0,\alpha_1,\alpha_2)
=\sum_s\det\bigl(\alpha_i(b_{s,j})\bigr)_{i,j=0}^2
\]
と記述している。このため単なる係数配列に交代性を仮定し忘れることがない。
外積 \(\Lambda^3V\) との比較はP0の課題として明示する。
\(F\) の変換は \(z_i=\sum_j(b_j)_i y_j\) の代入であり、\(P\) と同じ共変変換を誤って
施してはいけない。

`HasIsolatedGradientZero` と実際のscheme smoothnessの同値は `ChartComparison`・`CanonicalHypersurface` で検証済み。
全多項式Jacobiと座標生成元でのJacobiの同値はP3で証明済みである。

## 3. 証明の中心

原論文§3.1では、対称双線形形式 \(H\) の空間 \(K(P)\) を
\[
H(P(\alpha,\beta),P(\gamma,\eta))
+H(P(\beta,\gamma),P(\alpha,\eta))
+H(P(\gamma,\alpha),P(\beta,\eta))=0
\]
で定める。Jacobiatorは \(\sum_a F_a L_a\)、\(L_a\) は一次式に展開される。
gradientの一次syzygyがないことから \(L_a=0\) を得て、Hessianが \(K(P)\) に入る。

三次式の対称性
\(\operatorname{Hess}_F(p)(w,w)=2dF_w(p)\) と滑らかさから、この線形系は基点自由。
非退化な対称双線形形式を選び、\(P\) のsupport上に不変双線形形式を持つLie代数を作る。
式(3.2)を使って可解根基と階数2以上の単純因子を排除し、三次元因子だけを残す。
異なる因子間でHessianが消えるため、混合単項式も消え、\(F=\sum f_s(x_s,u)\) を得る。

ここで使う形式は**複素双線形**であり、Hermitian内積ではない。
`InnerProductSpace ℂ V` を流用しない。全Dynkin分類や全既約表現分類を丸ごと作る前に、
根基排除・高階数排除に必要な具体的な証拠の存在を小さく切り出す。

## 4. 依存関係

機械可読の正本は [tasks.json](tasks.json)。図は主要な経路を示す。

```mermaid
flowchart TD
  P["多項式・微分・syzygy"] --> H["JacobiとHessian条件"]
  P --> B["Hessianの基点自由性"]
  B --> L["非退化形式とLie代数"]
  H --> L
  W["共通零点の証拠補題"] --> S
  L --> S["三次元因子への分解"]
  H --> F["多項式のブロック分解"]
  S --> F
  F --> A["アフィン分類 A"]
  J["Jacobianブロックの互換性"] --> A
  G["射影表示・持上げ・降下"] --> T["幾何学的分類 T"]
  A --> T
```

| 群 | 原論文 | 主な完成条件 |
|---|---|---|
| P0–P4 | 補題2.1、3.1 | 実際のsmoothnessからHessian条件・基点自由性 |
| L0–L5 | 補題3.2 | 基点自由性からtrivectorの三次元直和分解 |
| P5–P6b | §3.3 | 多項式の分解と逆構成 |
| A | 第3項のアフィン核心 | `theorem113_affine` |
| G0–G2 | 補題2.2、命題2.3–2.4 | 全幾何学的sectionとの接続 |
| T | 定理1.1(3) | faithfulな `theorem113` と最終監査 |

証拠を与えれば \(H(v,v)=0\) と示すL2と、その証拠が実際に存在するL3/L4を混同しない。
同様に正則列からsyzygyを記述するStacks側の補題と、gradientの低次数syzygy消滅を導くP2は別である。

Lie理論の課題は任意の基点自由なcompatible形式族を仮定する一般補題として作る。
そのためL1へP3・P4の依存辺を加えず、AでHessianの族に適用する。
P5では、ブロックtrivectorの等式と双対基底から混合Hessianの消滅を直接得られる。
Lie括弧を経由する場合は、可換で完全な因子の証拠を保持する必要がある。

## 5. 分類から一般階数へ

分類の19課題は P0–P5・P6a・P6b・L0–L5・A・G0–G2・T である。
P2 は大域的な Koszul の第1ホモロジーの消滅を経由する。
`NcCubic.theorem113` は実際の射影切断について分類と逆構成を与える。

A-v66 の `thm:pg-normal` は周囲の射影空間と \(X\) の両方での一般階数 \(2k\) を含む。
`BlockRank` では複素双線形なベクトル積で三変数部分の像を求め、
`ProjectiveRank` を適用した。全ブロックから一つずつ偏微分を選び、その積に
中心変数、または中心がない場合には一つのブロック三次式を掛けた斉次式を使う。
その非消滅領域で錐と Euler 商、接超平面での階数が一致する。
[NormalRank](../NcCubic/NormalRank.lean) は標準表示があるとき、元の座標による全標準チャートで
同じ階数を与える。[BracketRank](../NcCubic/BracketRank.lean) は任意の二つの有限関数族の
括弧行列の階数に対する上界と、その達成の両方を証明するための道具である。
`Normal` はこの結果を表示の存在と逆構成に接続する。

## 6. 作業単位と終了条件

一つの作業で一つの明確な数学的補題を追加し、その型・証明・公理依存を確認する。
原論文の主張の弱化、係数体や次元の変更、genericへの限定は無断で行わない。
数学的な障害が判明すれば研究ノートと依存関係を現在の内容へ修正する。

未証明のノードは文書または命題の定義として保持する。`sorry` を並べた定理ファイルや
中心結果を仮定したtypeclassで緑のビルドを作ることを禁止する。
各最終型を原典の仮定・結論と独立に照合する。分類のレビュー結果を他の主張に流用しない。

`python3 scripts/check_blueprint.py` はオフラインで実行できる。
HTML 生成時には `scripts/blueprint_html.py` が Verso の xref.json を読み、
章見出しで省略されたリンク先 ID を補う。
固定したソースが隣にある場合は `python3 scripts/check_blueprint.py --source ../poisson-cubic`
でハッシュと網羅性も照合する。分類は `bash scripts/check.sh --normal-form`、
全体の完成は `bash scripts/check.sh --complete` で確認する。
全体に未完の課題があれば後者は非ゼロで終了する。実行状況は [STATUS](../docs/STATUS.md) を参照する。
