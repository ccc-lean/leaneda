module toggle_fsm_tb;
  logic clk = 0;
  logic rst;
  logic rst_t;
  logic [1-1:0] start;
  logic [1-1:0] stop;
  logic [1-1:0] run;
  logic [1-1:0] t_start;
  logic [1-1:0] t_stop;
  logic [1-1:0] t_e_run;
  leaneda_examples_toggle_fsm dut (.clk(clk), .rst(rst), .start(start), .stop(stop), .run(run));
  always #5 clk = ~clk;
  integer tb_fd;
  integer tb_code;
  integer tb_k;
  integer tb_errs;
  logic tb_ok;
  initial begin
    tb_fd = $fopen("toggle_fsm.vectors", "r");
    if (tb_fd == 0) begin $display("VECTORS FAIL: cannot open vectors"); $finish; end
    tb_k = 0; tb_errs = 0; rst = 1; 
    while (!$feof(tb_fd)) begin
      @(negedge clk);
      tb_code = $fscanf(tb_fd, "%h %h %h %h", rst_t, t_start, t_stop, t_e_run);
      if (tb_code == 4) begin
    rst = rst_t;
    start = t_start;
    stop = t_stop;
      #1;
      tb_ok = (tb_k >= 1);
          if (tb_ok && run !== t_e_run) begin $display("MISMATCH run k=%0d got=%h exp=%h", tb_k, run, t_e_run); tb_errs = tb_errs + 1; end
      tb_k = tb_k + 1;
      end
    end
    if (tb_errs == 0) $display("VECTORS PASS %0d cycles", tb_k);
    else $display("VECTORS FAIL %0d mismatches", tb_errs);
    $finish;
  end
endmodule
