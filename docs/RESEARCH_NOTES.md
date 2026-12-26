# 研究ノート

2026-12-27 / v1.5.0。現時点で有効な知識を整理する。Lean検証の状態はSTATUSを参照。

## 1. 非退化な対称形式の存在：Bertiniを不要にする証明

**状態：Leanの `NondegenerateForm.lean` で証明済み。新規性は主張しない。**

無限体 \(K\) 上の有限次元空間 \(E\) と、対称双線形形式の線形部分空間 \(L\) を考える。
任意の \(v\ne0\) に対して、ある \(H\in L\) が \(H(v,v)\ne0\) を満たすと仮定する。
このとき \(L\) は非退化形式を含む。

実際、階数が最大の \(B\in L\) を選び、その階数を \(r\) とする。
退化しているなら \(0\ne v\in\operatorname{rad}B\) を選ぶ。
\(\operatorname{rad}B\) の補空間 \(U\) における制限 \(A=B|_U\) は非退化で
\(\dim U=r\) である。任意の \(H\in L\) に対して、\(U\oplus Kv\) 上の行列を

\[
(B+tH)|_{U\oplus Kv}=
\begin{pmatrix} A+tC&tb\\tb^{\mathsf T}&td\end{pmatrix},\qquad d=H(v,v)
\]

と書く。全ての \(t\in K\) で \(B+tH\in L\) の階数は \(r\) 以下なので、この
\((r+1)\) 次行列の行列式は0。無限体であるため行列式多項式は恒等的に0である。
\(t\) の一次係数は \(\det(A)d\) である。最後の行と列の非対角成分を通る置換項は
少なくとも \(t^2\) を含むからである。\(\det(A)\ne0\) より \(H(v,v)=0\)。
全 \(H\in L\) に対して成立し、基点自由性に矛盾する。

必要なLean補題は、(i) bounded Nat値の階数の最大値、(ii) radicalの補空間での
非退化性、(iii) 制限の階数不等式、(iv) 無限体で全点消滅する多項式の零性、
(v) 上記行列式の一次係数である。Bertiniや射影schemeをこの箇所に導入する必要がない。
この証明自体は対称双線形形式について標数2を排除しないが、本研究の応用は複素数体。

### support上で先に作業する

\(W=\operatorname{span}\{P(\alpha,\beta)\}\) に \(P\) がsupportを持つことを示し、
\(K(P)\) を \(W\) に制限する。その像は基点自由なので上の補題を適用できる。
\(W\) 上でLie構造を作り、\([W,W]=W\)、\(Z(W)=0\) を示せばよい。
最後に \(V\) 内の補空間を中心座標に取る。\(V\) と \(W\) で同時に非退化な形式を
選ぶ一般開集合の議論を省ける。ただしsupport・制限・trivectorの比較は形式化する。

## 2. Lie理論の大きな存在定理から切り出す証拠補題

全ての \(a,b,c,d\) に対して
\[
H([a,b],[c,d])+H([b,c],[a,d])+H([c,a],[b,d])=0 \tag{K}
\]
とする。\(H\) の非退化性や不変性は以下の小補題には必要ない。

**根基を排除する証拠。** \(c\ne0\)、\([h,v]=cv\)、\([e,w]=v\)、
\([e,v]=[v,w]=0\) なら、(K)に \((h,v,e,w)\) を代入して \(cH(v,v)=0\)。
従って \(H(v,v)=0\)。\(v\ne0\) なら基点自由な全形式の族に対してこの証拠は存在できない。

**高階数因子を排除する証拠。** \([a,b]=v\)、\([h,v]=cv\)、
\([a,v]=[b,v]=0\)、\(c\ne0\) なら、(K)に \((a,b,h,v)\) を代入して同じ結論を得る。

**可換な因子。** \([b,c]=[c,a]=0\) なら (K) から
\(H([a,b],[c,d])=0\)。完全イデアルが互いに可換なら、括弧の線形spanを取って
その積全体で \(H\) が消える。最後のspanへの拡張は別の補題である。

初期コードの対応箇所は `NcCubic/LieObstruction.lean`。証拠の存在を示すL3/L4は
ここからは従わない。根基では極小可換イデアル・既約表現上の根基の作用・最高ウェイト、
単純因子では最高根の分解とroot-space bracketの非零性が必要である。

## 3. 使うべき微分・係数の経路

\(q^{ij}=\sum_aP^{ija}F_a\) のJacobiを展開し、\(\sum_aF_aL_a^{ijk}\) とまとめる。
\(L_a^{ijk}\) は一次式なので、滑らかな三次式のgradientが持つ低次数syzygyの消滅が
決定的である。「全点で多項式が零」と「多項式が零」の比較も係数体の仮定を明示する。

異なるactiveブロックの \(i,j\) に対する \(\partial_i\partial_jF=0\) は、
両変数を含む単項式がないことを意味する。対応する係数は \(d_i d_j\) 倍され、
標数0では非零係数を保つ。各単項式を一つのブロックへ割り当て、中心だけの単項式は
block 0へ置く。\(k\ge1\) がこの最後の操作に必要である。

Jacobianブロックの逆構成はsmoothnessを必要としない。
任意のpolynomial potentialに対する括弧の反対称性、Leibniz、Casimir、Jacobiを先に証明し、
中心変数を共有する独立activeブロックの和へ拡張する。

## 4. 既存ライブラリを適用する際の本質的な注意

- Stacksの `Koszul.Syzygies` の一部は単位イデアルを仮定する。原点で消えるgradient
  idealにはそのまま適用できない。`Koszul.Regular` → `Koszul.Relations` が適切な入口。
- `StacksFrontier` のLean証明と、元のStacksの文章との型の一致は別に確認する。
- gradient idealを含む素イデアルでの局所正則性と、大域H₁消滅・低次数syzygy消滅は
  `GradientRegularity.lean` で検証済み。全正次数Koszul消滅は `Geometry/GradedKoszul.lean` で追加証明済み。全多項式環での正則列は `PaperGradient.lean` による。
- 複素対称双線形形式とHermitian内積を区別する。
- 係数モデルの分類、外積の分類、幾何学的sectionの分類を比較定理なしに同一視しない。
- 数値実験やCASによる確認はLean証明ではない。必要なら証明書を生成して検証する。

## 5. 原論文と文献の確認範囲

原論文§2–3の式と証明経路を読んだ範囲では、具体的な反例や表示式の誤りは見つかって
いない。これは背景定理まで含む独立の完全証明、あるいはLean検証を意味しない。

EtingofのMIT講義ノートで、Proposition 16.9（根基のスカラー作用、印刷p.88）、
§19.4（root decomposition）、Theorem 25.17（最高ウェイト）、§32.2（最高根）の
参照位置を確認した。具体的なroot bracket非零性と階数1の三次元性については、
mathlibの型へ合わせる依存関係をさらに詰める。URL等は `references.bib` に記載する。

## 6. 完成した幾何学的接続

`NcCubic.theorem113 : NcCubic.Geometry.GeometricClassificationStatement` を証明した。
実際の非零大域双ベクトルとその全開集合上の誘導括弧を対象とし、標準表示や比較を入力しない。

### 任意の切断から標準表示へ

1. `CubicAmbientLift` は実際のEuler外積列・twistのコホモロジー消滅と制限列から、
   任意の超曲面上の双ベクトルをambientへ一意に持ち上げる。
   その制限は元の引き戻し・押し出し随伴の単位写像である。
2. `CanonicalEulerLiteralData` は標準twist双対同型と実際のbiproductの包含・射影から
   Euler中央項の同型を構成する。`CanonicalDataRatioAction` はこの同型と元のEuler商の
   合成が持つ比座標への作用を計算する。
3. `ExteriorSiteNativeBridge` は一般のschemeでsite側とnative側の直和・外積を比較する。
   `BufferedExteriorSurjectivity` と `BufferedQuadraticLift` は、元のEuler商のΓ全射性から
   実際の二次切断を直接構成する。
4. `QuadraticProjectiveComparison` は、任意の標準チャートの部分開上で二次係数と括弧を比較する。
   比座標の生成元対での一致から、実際の相対双導分の全開集合上の一致を得る。
5. 実際の引き戻し自然性と超曲面の法線方程式の消滅から係数の可除性を導く。
   Euler補正で水平な二次代表を作り、graded Koszulの高次完全性と次数比較から定数trivectorを得る。
   `GeometricRepresentationCore` がこれらを接続し、`GeometricRepresentation` が実際の標準Euler同型を代入する。
6. 構成した標準表示と括弧の単射性から、元の構成写像の全射性を得る。
   `GeometricRepresentationEquiv` は単射性・線形性と合わせ、元の外積三乗と実際の大域切断の複素線形同型を構成する。

### Jacobiと逆方向

実際の超曲面上の標準括弧がJacobiを満たすことと、勾配縮約が全多項式上でJacobiを満たすことを比較した。
Euler場との外積のF可除性を幾何から導き、斉次商の交代性・divergence・gradient horizontality・
Euler恒等式・定数syzygy消滅を使う代替経路で、可除性を仮定に残さない。

標準外積双対射の行列式公式を計算し、有限局所自由性から実際の同型性を証明した。
Smoothからこの標準同型を供給し、任意の定数trivectorから実際の双ベクトルを構成する。
`GeometricCanonicalDirections` は、標準表示からブロック正規形への方向と、
正規形から非零Poisson切断への方向を接続する。`Completion.lean` が元の最終型を証明する。

### Koszulの数学的範囲

P2は孤立gradient条件からgradient商の次元0を示し、局所Cohen–Macaulay性と正則列を使い、
局所化したKoszul完全性を大域へ戻す。大域正則列には別途、分母の定数項を利用する。
斉次イデアル I と斉次元 x について sx∈I かつ s(0)≠0 なら x と同次数の成分 s(0)x が I に入る。
各初期部分列の生成イデアルに対し被乗数も斉次成分に分けて、原点での正則性を大域化できる。
表示に使う高次完全性は `GradedKoszul` と `ExteriorKoszul` で別途供給し、
係数次数の射影から定数preimageを得る。低次数syzygy消滅だけで高次完全性を済ませない。

### 層の比較での型指定

`AlgebraicBivector`・`bivectorSheaf`・`tangentSheaf` の引数には `X := ...`・`S := ...` を明示する。
同じ射影scheme・構造射でも、推論で選ばれるAPIの表記が異なると、Kähler微分や外積の内部で
大きな定義的等式の検証が生じる。直和・外積の境界は一般のscheme上で証明した明示的同型を使う。
構造射の表記を変える場合は、まず射の通常の等式を証明し、`BivectorMorphismCongr` で移送する。
`ProjectiveBivectorTransport` と `ProjectiveAmbientReindex` はこの移送と全開集合上の括弧の保存を実装する。
これらは実際の等式・同型による移送であり、幾何学的な比較を新たな仮定にしない。

### Poisson条件の形式化の範囲

原論文印刷p.2は基礎体をℂとし、p.4のEuler/Koszul論では射影schemeと飽和イデアルを用いる。
本文はholomorphic・解析的カテゴリーと明示していない。現在のSchemeによる型はこの代数的読解に忠実である。
Poisson条件は、実際の双ベクトルの標準的な誘導双導分の全開集合上のJacobi恒等式で定義する。
これは標数0でSchouten自己括弧の消滅と同値になる通常の定義選択である。
別個のSchouten演算やその同値定理、解析的切断・GAGAの比較をLeanで証明したとは主張しない。
G2の受入条件とBlueprintはこの範囲にそろえ、最終型と実際の証明依存は独立レビューした。

### 依存生成物

3 workspaceは固定した同一のroot `.lake/packages` を共有する。
TeX実行系の補完はworkspace内に置き、`docs/TEX_RUNTIME.md` に記録する。
最終検証は `lake build` と `bash scripts/check.sh --complete` による。

## 7. 古典論文 A-v66 への対応

### 一般階数と退化イデアル

[主原稿](../papers/nc-cubic-lean.tex) の直線商とその応用は `PaperBlockRank.lean` で検証した。
`CubicLocus.Generically F` は斉次式 D の非消滅条件を与え、V(F) 上での非空性と、
この開集合で消える全多項式が F で割り切れることを要求する。周囲には F＝0 を使う。
零勾配のブロックでは Euler 方向が像に入るには座標自体の消滅が必要である。
`CubicLocus.prime_cubic` では、二因子の生成イデアルが真なら勾配の孤立零点条件と
Krull の高さ定理から変数の数が2以下になる。因子の斉次性は仮定しない。非単元の因子を含む
極大イデアルの斉次核は素であり、二因子が互いに素ならその非単元の因子を含む。
原点での評価が零となるため、両因子が非単元ではあり得ない。
射影空間の次元添字は超曲面の次元 n より1大きい。`RatioRank.lean` で比座標の微分の核を Euler 直線と同定し、その商からの単射で sharp 写像を押し出した。
`PointEvaluation.lean` では斉次局所化の評価を実際の構造層の切断に移した。分母の三乗を扱うとき、局所化に用いる元を分子側と同じ部分モノイドの対として明示すると型照合の計算量を抑えられる。
`ChartRank.lean` は任意の有限個の関数の括弧行列を比座標の行列経由で分解し、制限の全射性から超曲面の全関数へ移す。最終的に `NormalRank.lean` は標準表示を持つ括弧にこれらを適用する。

`BlockData` の入力は基底と斉次三次式の分解であり、体積の和を定義して三重ベクトルを得る。`Paper.normal` は順方向と逆方向に共通の `NormalDisplay` を返す。実際の延長に対して構造層の括弧の等号を示してから階数を移す。`Paper.log` では体積縮約の係数を階乗まで特定し、捻った形式は標準チャートでの多項式性と変換則により与えた。これは Stacks の大域切断とチャート表示の一般同型を主張するものではない。

`ZeroBlock` の下界は三変数で中心微分の二次式の生成イデアルに高さ定理を適用する。三中心変数で混合項を選んだ例の滑らかさは偏微分から直接示せる。
`Thickening` は中心座標ごとに斉次商の次数零局所化をその座標が1の切片に置き換える。横断長は体への基底変更後の環自身の組成長を用いる。一般の臨界被覆では特殊ファイバーの Hilbert 関数と斉次基底の持上げから自由性を証明した。`Paper.cover` は双対化層に次数付き Ext の層化を用い、任意の正則列表示で Koszul 分解の最上段を計算した。

`Casimir` は P2 と G2 の括弧計算だけで示した。射影イデアル層の安定性を比座標で計算し、三次式の微分による縮約と勾配の一次関係の消滅で中心性を得る。正規形や Jacobi の仮定はこの含意に不要。

`Ideal` では j 個のブロックの集合 I を固定する。各 s から偏微分を一つ取った積に対し、中心座標を掛ける項、I 外のブロックの座標を掛ける項、I 内の t の因子を p_t に置き換える項を使う。Euler と q の第 j 外積の係数を両方向に比較する。`Degeneracy.euler_criterion` は環の冪零元を許してこの判定を与える。`ambient_vanishing` と `tangent_vanishing` でチャートと接超平面に移せる。偏微分イデアルの根基に各変数が属することから、座標が1の全ての商環で法線を選んだ。`Degeneracy.restriction_unique` は超曲面への制限を押し出しの条件で一意に定める。`ideal_characterization` は任意の商環で零となるという性質が三種類の式のイデアル層を特徴づけると示す。X への制限は F を加える。集合としての台や飽和前の斉次イデアルとイデアル層を区別する。Bondal で平面制限が恒等的に零ならその平面内の直線を選べる。join の包含から直ちに既約成分であるとは言えない。非零なら既約な斉次因子を一つ選ぶ。独立な座標の各因子を順に加えて消滅イデアルの素性を両側への多項式代入で示し、狭義の包含列と高さ定理を突き合わせる。次数零局所化を変数が1の切片に置き換え、非空の各チャートで次元を一つ落とした。`Join.join_in_rank` で閉埋込を得る。次に零構造および j がブロック数以上の場合を全体の次元計算に帰着させる。

### 固定スキーム、族と成分数

- `Geometry/GeometricRepresentationEquiv.lean` の `hypersurfaceExteriorBivectorEquiv` と全開集合の括弧比較、`Geometry/CubicAmbientLift.lean` の一意な延長を `Paper.represent` で接続した。自己 Schouten 括弧が Jacobiator の2倍であることを錐と構造層の両方で確かめた。`Paper.jacobi` は両条件の同値と延長が Poisson であることを与える。族では (F,P) を (aF,a⁻¹P) と同一視する。`PaperJacobiBaseChange` と `PaperJacobiParameters` で自己括弧の係数イデアルの基底変更、二次性、外積三乗を使った商環の点を検証した。非被約底上の幾何的切断との対応は別の課題である。
- `ne:blocks` の縮約の外積平方では異なるブロック間の二次単項式が全て現れる。`PaperBlocksSquare.lean` は係数2と体積元の係数を含む。混合積イデアルが平面の素イデアルの交叉であることを使い、座標環の被約性と極小素イデアルを得た。空の直和を許す拡張では零次元空間の原点スキームを空和と同一視しない。ブロックの順序以外の基底の一意性や、中心三次式の各項への割当ての一意性は不要。
- 非楕円型の二例では、全開集合の Schouten 自己括弧に線形汎関数を作用させて得る係数イデアルと錐上の Jacobi 方程式のイデアルが等しい。和の点での双対数点から横断33変数に関する係数行列をとり、行列式で局所化して平面と同型になることを使う。
- 三重ベクトルの支持の次元 3k と Poisson 一般階数 2k を区別する。相対成分の非包含には支持の階数の半連続性と次元の狭義減少を両方使う。算術の型は `NcCubic.Paper.NumbersStatement`。自然数の減算には 3k≤N、隣接差には 3(k＋1)≤N を使い、次元の差は整数で扱う。
- 固定スキームの成分は集合分割、固定商の成分は整数分割、相対商の成分は一般階数で添字付けられるという三つの主張を別々に検証する。相対スタックの点に沿う2ファイバーと残余 gerbe に沿うものを混同しない。

### 有限計算と解析的な課題

固定した原典のルートで Python と SymPy を用いて次を実行する。

```bash
python3 computations/verify_nonelliptic_components.py --direct
python3 computations/verify_hessian_split_obstruction.py
```

前者は二つの七変数三次式で 35 列の線形化の階数33、小行列式 8916100448256 と −4565043429507072 を与える。`PaperMinor` で Jacobi 方程式の一次項から両行列を再構成した。012 と345の列を除いた小行列の行番号、置換符号、三角性、対角積、核の等号を Lean で証明した。双対数上の接空間との比較、平面の包含と局所次元の一致は別々に示す。後者の対称化行列の冪等元の階数は 0,1,2,4,5,6。単一の反例の計算であり、Hessian 軌跡の平面から分離を得る一般定理は別途必要である。

第一積分の微分の核と Poisson 分布の一致、解析的な葉の極大性、代数的閉包の既約性を分けて扱う。分離型四様体の被約零スキームと退化因子の特異スキームは区別する。高次消失の持上げ障害は次数 d の超曲面での twist d、空でなく各連結成分が正次元の滑らかな中心、r≥2 の範囲で検証する。
