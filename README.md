# CelVerus

CelVerus searches visible Verus contracts for proof steps, proposes proof bodies in the remaining local context, and verifies the selected candidate in the original crate.

## Linux repository experiment

The queue runs CelVerus, the official KVerus function-level prover (eb08a42f), and Microsoft's VeruSAGE agent (828bf018). The target lists contain the 104 MathSpec proof functions and the 114 active CortenMM proof functions in the existing development panel. Each target retains its original signature and surrounding code. Each method gets one attempt, 1,800 seconds including replay, and USD 0.10 with gpt-6.1-terra/low. Input, cached input, and output are priced at USD 1.00, 0.05, and 5.00 per million tokens. The batch records missing usage separately and retains the corresponding fee reservation.

CelVerus indexes contracts and spec definitions with executable and proof bodies erased. It checks the empty body, contract chains, interval induction, arithmetic decision procedures, marginal postcondition coverage, induction frames and contract-derived recurrence steps. Branch probes can isolate an induction obligation or certify a sufficient consumer premise and its scalar boundary. The model completes a local branch or edits the program-selected draft using its latest verifier feedback. Diagnostic checks use a task copy. Acceptance requires replay of the proposed body in the original crate with the original contract. Successful attempts retain the program skeleton (`seed.rs`), proof (`proved.rs`), generation stage and retained lexical token counts. Comparison sums retained and final tokens across successful targets, excluding the outer braces.

KVerus indexes the masked crate with PromeX and uses the Nomic embedding model and vstd index. We apply two integration patches to the pinned KVerus source. One resolves Verus diagnostics within the task copy, the other clips the function-level refiner's ten-line diagnostic window to the file boundaries. VeruSAGE receives the masked target module, with each proof candidate projected into the original crate for verifier feedback. The common evaluator transplants only the generated target body into a pristine checkout.

On the Windows research workstation, run the following in the PowerShell session with the working SSH identity and GitHub credentials.

```powershell
python "D:\科研工作区\CelVerus\deploy.py"
```

The launcher tries a normal push to the configured GitHub origin. It uses a Git bundle for the same commit when the server cannot clone from GitHub or the local push fails. Releases share the Nomic weights and vstd index. The current provider URL and API token travel through SSH stdin to the detached runner. The SSH key stays on the workstation. The launcher prints the absolute log path. All remote data live under the specified CodeVerify directory. The first installation requires Linux x86-64 with git, Python 3, a C/C++ build toolchain, curl and unzip, and network access to the pinned sources and dependency registries. Experiments require access to the API provider.

[Target panels](panels) · [Batch entry point](remote/batch.py) · [Proof generation and replay](remote/worker.py) · [Source modules](03-studies/S012-shared-contract-cuts/02-src)

## 运行和续跑

在本机 PowerShell 进入此仓库。部署脚本会复用已生成的资源包，在 Windows 上使用系统 OpenSSH。握手或连接中断时，分别等待 3、8、20 秒再次连接。单独检查连接可运行 `python deploy.py --check-ssh`。

| 命令 | 用途 |
|---|---|
| `python deploy.py --stop` | 停止上次部署的队列及其子进程，保留该次运行的日志、费用和回执。 |
| `python deploy.py --push-only` | 开 VPN 时推送 main 到 GitHub，成功后记录提交并退出。 |
| `python deploy.py --ssh-only` | 关 VPN 后通过 SSH 部署上一步记录的提交，并启动实验。 |
| `python deploy.py` | 上传当前提交，在指定目录后台启动。 |
| `python progress.py --watch` | 每 30 秒显示运行阶段、当前任务，以及各组总数、已记录、通过、未证出和异常数量。Ctrl+C 结束本地观察。 |
| `python compare.py` | 按 benchmark 比较三组都有有效结果的同一批题。给出通过数、配对胜负、请求、token、费用和时间，并列出各组已记录任务的总支出。 |
| `python progress.py --errors` | 查看异常的方法、题号、原因、日志位置及剩余预算是否允许续跑。 |
| `python resume.py` | 完成待运行任务，并在各题剩余预算内重试异常或中断的任务。 |
| `python resume.py --failed-only` | 只补跑异常或中断的方法与题目组合。 |
| `python resume.py --run ffec963bb386 --repair-environment` | 给该批次安装共享环境启动器，并按已记录的进度和预算续跑。 |

各版本共用 `/data1/jfeng/CodeVerify/shared/environment` 下的一套 Python、Rust、Verus、基线和索引。首次迁移优先采用已经完成安装的旧 runtime，通过符号链接保留虚拟环境原有的绝对路径。请保留该链接指向的目录。新机器只在首次启动时安装依赖。各版本的实验代码、回执、日志和费用保存在各自的运行目录。切换版本时，部署器在启动新队列前停止上一次部署的队列。

单题异常会落盘，队列继续下一项。整批结束时，异常汇总写入该次运行的 `runtime/failed-tasks.json`。每次尝试的日志、时间和用量回执独立保存在任务目录下，续跑时累计核算。正常结束但未证出、达到时间或费用上限的任务保留原成绩。首次依赖安装及原仓预检的错误记录在 `runtime/batch.log`。启动时的锁防止对同一批次重复发起任务。
