# Codexでの開始・継続

2026-12-27 / v1.0.0

[研究方針](RESEARCH_PLAN.md) と [AGENTS.md](../AGENTS.md) を読む。
[poisson-cubic の固定版](../paper/poisson-cubic.json) の本文・付録にある
すべての定理・命題・補題・系・例が対象である。分類の参照版の定理1.1(3)は証明済みである。

## 1. 環境を用意する

Codex Cloudの環境作成で `uedakazushi/nc-cubic-lean` を選択する。
環境のセットアップに次を実行させる。

```bash
bash scripts/bootstrap.sh
```

ルートの `lake build` は Verso HTML に加えて LuaLaTeX PDF も生成する。
環境に `lualatex`、`kpsewhich`、`luatexja` と必要な TeX Live パッケージを
インストールする。出力先は `blueprint/verso/_out/site/pdf/main.pdf`。
TeX が無い場合、PDF の生成を黙って省略せず全体ビルドは失敗する。

Stacks の大きな Git partial clone が `HTTP 400` で中断された場合は、
固定 SHA に対する `--refetch --no-filter` を使って自動的に一度復旧を試みる。
依存解決以外の失敗はそのまま報告し、プロキシ・認証・TLS設定は変更しない。

準備済み環境を使う通常の作業では次を実行する。

```bash
source scripts/env.sh
bash scripts/check.sh
python3 scripts/check_blueprint.py
python3 scripts/next_task.py
```

上の Blueprint 検査はオフラインで実行できる。固定版の原典を隣に用意したら
`python3 scripts/check_blueprint.py --source ../poisson-cubic` でファイルのハッシュと
網羅性も照合する。環境の作成や公開、将来のタスクの起動はリポジトリへの保存とは別に扱う。

参考資料

- https://learn.chatgpt.com/docs/environments/cloud-environments
- https://learn.chatgpt.com/docs/agent-configuration/agents-md

## 2. 最初の指示

以下を通常のタスクの指示として送る。

> AGENTS.mdとdocs/RESEARCH_PLAN.mdを読み、docs/STATUS.mdとblueprint/tasks.jsonを確認して、
> poisson-cubic A-v66 の形式化を進めてください。まず scripts/check.sh で基盤を検証し、
> 依存関係が整った未完了の課題を選んで、定理・証明・検証まで実装してください。
> mathlibとAxiom Stacksの固定版を必要に応じて調べ、独立した課題は並列に進めてください。
> 小さな補題を一つ終えただけで停止せず、実行可能な間は次の課題へ進んでください。
> 原定理の意味を変えず、証明穴や独自公理を導入しないでください。
> 検証済みの区切りでmainへ保存し、現在の方針・未解決箇所・次の着手方法を更新してください。

最優先は証明した直線商の補題を使った一般階数 \(2k\) である。周囲の射影空間と超曲面の両方を扱う。
継続時は「研究方針を読み、現在の未完了課題から続けてください」でよい。
モデル名や実行時間は環境で利用できるものに従う。APIキーや外部の定理証明サービスを
必須にしない。GitHub Actions は追加・起動しない。

## 3. 制限付きネットワークの候補

実際に使う宛先を環境設定で許可する。GitHubの認証は環境側の接続を使い、tokenを
ソースやログに入れない。初期取得・依存解決で使う主なホストは次のとおり。

| 用途 | ホスト |
|---|---|
| Leanの公式配布入口 | `releases.lean-lang.org` |
| Gitとreleaseへのredirect | `github.com` |
| release asset本体 | `release-assets.githubusercontent.com` |
| API、固定ソース、tarball | `api.github.com`, `raw.githubusercontent.com`, `codeload.github.com` |
| mathlibのキャッシュ | `cache.mathlib.org`, `lakecache.blob.core.windows.net` |
| 数学・ライブラリ調査 | `leanprover-community.github.io`, `stacks.axiommath.ai`, `stacks.math.columbia.edu`, `ocw.mit.edu` |

キャッシュ配布先は固定版の `Cache/Infra.lean` 等と実際の通信先を確認する。
`releases.lean-lang.org` のみ許可しても、redirect先が許可されていなければ取得は失敗する。
403が出たら、失敗した正確なホストを調べ、環境設定を修正・再公開する。
proxyを外す、TLS検証を無効にする、別の経路で制限を回避するといった修復はしない。

## 4. Stacksを使う作業

[独立したStacks package](../integrations/stacks/README.md) を読む。
基本ライブラリのビルドとStacks全体のビルドを結び付けない。
正則列からKoszul関係式を得る検証先と、実際のgradientへの適用を区別する。
importしたというだけで対象定理の証明済み範囲を広げない。

## 5. 終了前の操作

分類には `bash scripts/check.sh --normal-form`、全体の完成判定には
`bash scripts/check.sh --complete` を使う。後者は未完の間は非ゼロで終了する。
`lake build` と `latexmk papers/nc-cubic-lean.tex` は別々に行い、未実行項目と制約を記録する。

現行の原稿・ノート・研究方針・README・STATUS・課題と Blueprint を揃え、他の変更を保持して
通常のコミットで main へ push する。その後、共同研究 hub の該当項目を更新し、保存結果を
個別に確認する。共有範囲を守り、force push、履歴破棄、無断の外部通知は行わない。
