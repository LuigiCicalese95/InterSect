# InterSect

InterSect è un campionatore per formule SMT guidato da intervalli. Dato un file SMT-LIB 2 soddisfacibile, genera modelli diversi tra loro restringendo, a ogni giro, il dominio delle variabili con maschere di intervalli scelte in modo casuale e controllate con un test di uniformità. Il solver usato è Z3.

Questo repository è il fork di [GerardoIuliano/InterSect](https://github.com/GerardoIuliano/InterSect) usato per il progetto del corso di Ingegneria del Software – Tecniche Avanzate. Il ramo di lavoro è `development`.

## Contenuto del repository

```
InterSect/
├── scripts/
│   ├── run_sampler.py          esempio di esecuzione su un benchmark
│   ├── solver_utils_typed.py   campionatore (intervalGuidedSampler) e gestione dei tipi
│   └── solver_utils.py         maschere di intervalli, test di uniformità, chiamata a Z3
├── benchmarks/
│   ├── slacks-80/              80 formule QF_LIA con variabili Int
│   └── automatark-lu-80/       80 formule QF_S con variabili String
├── requirements.txt
└── LICENSE
```

## Requisiti

- Python 3.12. Le versioni dei pacchetti in `requirements.txt` sono fissate; con Python 3.12 si installano tutte da wheel precompilate.
- Nessun altro software: Z3 è installato dal pacchetto `z3-solver`.

## Installazione

Dalla radice del repository, crea un ambiente virtuale e installa le dipendenze.

### macOS e Linux

```bash
python3.12 -m venv venv
source venv/bin/activate
python -m pip install --upgrade pip
python -m pip install -r requirements.txt
```

### Windows (PowerShell)

```powershell
py -3.12 -m venv venv
venv\Scripts\Activate.ps1
python -m pip install --upgrade pip
python -m pip install -r requirements.txt
```

Per controllare l'installazione:

```bash
python -c "import z3; print(z3.get_version_string())"
```

Il comando stampa `4.15.4`.

## Esecuzione

### Esempio pronto

`scripts/run_sampler.py` campiona la formula `benchmarks/slacks-80/10-12.slack.smt2`. Il percorso del benchmark è relativo, quindi lo script va lanciato dalla radice del repository:

```bash
python scripts/run_sampler.py
```

Con i valori dello script (`timeout=300`, `threads=60`) l'esecuzione dura fino a cinque minuti. Su una macchina con pochi core conviene ridurre `threads`.

### Uso da Python

Per un altro file o altri parametri si chiama direttamente `intervalGuidedSampler`. Esempio, sempre dalla radice del repository:

```bash
cd scripts
python -c "
from solver_utils_typed import intervalGuidedSampler
intervalGuidedSampler('../benchmarks/slacks-80/10-12.slack.smt2', timeout=30, threads=2, num_samples=5)
"
```

Questo esempio si ferma dopo 5 modelli SAT oppure dopo 30 secondi.

Parametri principali:

| Parametro | Default | Significato |
|---|---|---|
| `smt_filepath` | obbligatorio | File SMT-LIB 2 da campionare. |
| `free_vars` | `None` | Variabili da campionare; con `None` le prende tutte. |
| `theta` | `256` | Soglia di partizione. Una variabile Int con dominio più piccolo di `theta` viene enumerata; le altre ricevono una maschera di intervalli. |
| `coverage` | `50` | Percentuale del dominio che la maschera deve coprire. |
| `delta` | `0.0050` | Larghezza di ogni intervallo della maschera, come frazione del dominio. |
| `U` | `2**256 - 1` | Limite usato quando una variabile non ha limiti espliciti nella formula. |
| `timeout` | `None` | Durata massima in secondi; `None` vuol dire nessun limite di tempo. |
| `threads` | `None` | Processi usati per generare le maschere in parallelo. |
| `num_samples` | `None` | Numero di modelli SAT dopo cui fermarsi. |
| `results_root` | `None` | Cartella dove creare la cartella dei risultati; con `None` è la cartella padre del benchmark. |
| `output_filename` | `None` | Nome del CSV; con `None` è il nome del file SMT con estensione `.csv`. |

L'esecuzione termina alla prima di queste condizioni:

- raggiunto `num_samples`;
- scaduto `timeout`;
- arresto anticipato bayesiano: dopo almeno 20 tentativi, la quota stimata di tentativi SAT è sotto 0,53 con confidenza 0,95.

## Output

I risultati vanno in un CSV, in una cartella accanto a quella del benchmark:

```
benchmarks/<cartella benchmark>_results_interval_guided_sampler_cov<coverage>/<nome file>.csv
```

Per l'esempio sopra: `benchmarks/slacks-80_results_interval_guided_sampler_cov50/10-12.slack.csv`.

Ogni riga è un tentativo. Colonne:

- `status`: esito del solver (`SAT`, `UNSAT` o `UNKNOWN`);
- `mask_var_pairs`: variabili mascherate e intervalli della maschera;
- `mask_bounds`: per ogni variabile mascherata, nome, tipo e limiti del dominio;
- `time`: tempo del tentativo;
- una colonna per ogni variabile campionata. Con esito `SAT` contiene il valore del modello; con `UNSAT` o `UNKNOWN` contiene solo i valori assegnati alle variabili enumerate.

Se il CSV esiste già, le nuove righe vengono aggiunte in coda e i modelli SAT presenti contano per `num_samples`.

Il campionatore lavora su una copia della formula in `tmp/tmp_<id>.smt2`, nella radice del repository. Il file resta anche a fine esecuzione e si può cancellare. Le cartelle `tmp/` e `benchmarks/*_results*/` sono escluse da git.

## Test

La suite usa pytest e misura la branch coverage con coverage.py sui tre moduli in `scripts/`. I test di unità stanno in `tests/unit/`, quelli di sistema in `tests/system/`. Il piano è in `_ista_docs/02_Pre-Modification_System_Testing.pdf`.

Per installare le dipendenze di test:

```bash
python -m pip install -r requirements-dev.txt
```

Per lanciare la suite, dalla radice del repository:

```bash
pytest
```

La configurazione è in `pytest.ini` e `.coveragerc`: il comando stampa anche la copertura, con le righe e i rami non coperti. Per eseguire un solo file o un solo test si danno il percorso o l'opzione `-k`:

```bash
pytest tests/unit/test_infrastructure.py
```

Le fixture comuni sono in `tests/conftest.py`: seme fissato prima di ogni test, directory temporanea per `results_root`, sostituzione di `run_z3_and_get_model` nei test che non hanno Z3 per oggetto, e un limite di tempo che ferma un test rimasto in attesa. Il seme vale per il processo dei test. I processi del `ProcessPoolExecutor` non lo ricevono a ogni test: con il metodo `fork` (Linux, quindi GitHub Actions) ereditano lo stato del processo dei test, con `spawn` (macOS, Windows) partono da uno stato non fissato. Un test non deve quindi dipendere dai valori generati nei processi del pool.

GitHub Actions lancia lo stesso comando con Python 3.12 a ogni push e a ogni pull request su `development` (`.github/workflows/tests.yml`) e salva il rapporto di copertura come artefatto.

## Licenza

MIT, vedi [LICENSE](LICENSE).
